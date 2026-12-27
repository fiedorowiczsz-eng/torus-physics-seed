import SeedCore.V5.LiePotential.BchABound
import SeedCore.V5.LiePotential.BchAPlate

/-!
# Jawna dolna granica energii dla wszystkich gałęzi

Dla rogu o osiach north i tilt składowa poprzeczna drugiej osi to 24/25.
W szczególności q² E ≥ (24/25 · t · sin(2t))² / 2.
Sumujemy obie orientacje wskazanej ściany.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.L5_JRCurrent (turn turn_hopf)
open SeedCore.V5.B1Restrict (axis axis_self faceSum)

theorem north_pair (Y : Color) : trPair Y.val (blochHiggs north) = (Y.val 0 0).re := by
  have ht := congrArg Complex.re (traceless Y)
  simp only [trace_fin_two, Complex.add_re, Complex.zero_re] at ht
  simp [trPair, trace_fin_two, north, blochHiggs_explicit, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

theorem north_turn {U : Mat2} (hu : IsUnitaryMat U) :
    trPair (U * blochHiggs north * Uᴴ) (blochHiggs north) =
      1 - 2 * ‖U 0 1‖ ^ 2 := by
  have h := north_pair (adj hu (fromSeed north))
  change trPair (U * blochHiggs north * Uᴴ) (blochHiggs north) =
    ((U * blochHiggs north * Uᴴ) 0 0).re at h
  rw [h]
  have hr := congrArg Complex.re (congrFun (congrFun hu.2 0) 0)
  simp [north, blochHiggs_explicit, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] at hr ⊢
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hr ⊢
  linarith

theorem tilt_offdiag (s : ℝ) :
    ‖hopfRot s tilt 0 1‖ ^ 2 = (24 / 25 * Real.sin s) ^ 2 := by
  have h : hopfRot s tilt 0 1 = ((24 / 25 * Real.sin s : ℝ) : ℂ) * Complex.I := by
    rw [← turn_hopf tilt_unit]
    norm_num [turn, Matrix.smul_apply, blochHiggs_explicit, tilt]
    ring
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem angle_lower {t s : ℝ} (ht' : t < Real.pi)
    (he : hopfRot s north = hopfRot t north) : t ≤ |s| := by
  obtain ⟨k,hk⟩ := (hopf_eq_iff_mod north_unit s t).mp he
  rcases lt_or_ge k 0 with hn | hp
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h := mul_le_mul_of_nonneg_left hk' (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    exact le_trans (by linarith : t ≤ -s) (neg_le_abs _)
  · have hn : (0 : ℝ) ≤ k := by exact_mod_cast hp
    have h : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
    exact le_trans (by linarith : t ≤ s) (le_abs_self _)

def defect (U : Mat2) (A : Color) : ℝ :=
  trPair A.val A.val - trPair (U * A.val * Uᴴ) A.val

theorem defect_axis (s c : ℝ) :
    defect (hopfRot s tilt) (c • fromSeed north) = 2 * (c * (24 / 25 * Real.sin s)) ^ 2 := by
  have hu := adjoint_unitary (hopf_su2 tilt_unit s)
  have he : trPair (blochHiggs north) (blochHiggs north) = 1 := axis_self north_unit
  simp only [defect, Submodule.coe_smul, fromSeed, Matrix.mul_smul, Matrix.smul_mul,
    trPair_smul_left, trPair_smul, he, north_turn hu, tilt_offdiag]
  ring

theorem defect_lower {q t : ℝ} (ht : 0 < t) (ht' : t < Real.pi)
    {A : Color} (he : link q A = hopfRot t north) (s : ℝ) :
    2 * (t * (24 / 25 * Real.sin s)) ^ 2 ≤ q ^ 2 * defect (hopfRot s tilt) A := by
  let c := axis north A.val
  have ha : A = c • fromSeed north :=
    logarithm_on_axis north_unit (Real.sin_pos_of_pos_of_lt_pi ht ht').ne' he
  rw [ha, link_axis north_unit] at he
  have hl := pow_le_pow_left₀ ht.le (angle_lower ht' he) 2
  rw [sq_abs] at hl
  rw [ha, defect_axis]
  have hm := mul_le_mul_of_nonneg_right hl (sq_nonneg (24 / 25 * Real.sin s))
  linarith

variable {n : Fin 3 → ℕ}

theorem oriented_pair_le {a b : Fin 3} (hab : a ≠ b)
    (F : SeedCore.V5.B1Restrict.Faces n) (hp : ∀ i j z, 0 ≤ F i j z) :
    (∑ x, F a b x) + (∑ x, F b a x) ≤ faceSum F := by
  let R := fun i => ∑ j, ∑ z, F i j z
  have hr (i : Fin 3) : 0 ≤ R i :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun z _ => hp i j z
  have hl (i j : Fin 3) : (∑ z, F i j z) ≤ R i :=
    Finset.single_le_sum (f := fun k => ∑ z, F i k z)
      (fun k _ => Finset.sum_nonneg fun z _ => hp i k z) (Finset.mem_univ j)
  refine le_trans (add_le_add (hl a b) (hl b a)) ?_
  change R a + R b ≤ ∑ i, R i
  rw [← Finset.sum_pair hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hr i)

def lengthSq (A : Color) : ℝ := trPair A.val A.val

theorem lengthSq_neg (A : Color) : lengthSq (-A) = lengthSq A := by
  rw [lengthSq,lengthSq,trPair_color,trPair_color,norm_neg]

theorem rectangle_gap {t q : ℝ} (hp : 0 < t) (ht : t < Real.pi / 2)
    {A B C D : Color} (h1 : link q A = hopfRot t north)
    (h2 : link q B = (hopfRot t north)ᴴ * (hopfRot t tilt * hopfRot t tilt))
    (h3 : link q C = hopfRot t tilt) (h4 : link q D = hopfRot t tilt) :
    (24 / 25 * t * Real.sin (2*t)) ^ 2 ≤ q ^ 2 * lengthSq (A+B-C-D) := by
  have hu := hopf_su2 north_unit t
  have hw := hopf_su2 tilt_unit t
  have hs := split_bound h1 h2 h3 h4 (cancel_unitary (adjoint_unitary hu) _)
    (adjoint_unitary (su2_mul hw hw))
  change defect (hopfRot t tilt * hopfRot t tilt) A ≤ 2 * lengthSq (A+B-C-D) at hs
  rw [hopf_add tilt_unit, ← two_mul] at hs
  have hd := defect_lower hp (by linarith) h1 (2*t)
  have hm := hd.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg q))
  linarith

variable [∀ i, NeZero (n i)]

theorem plane_le_energy (A : Potential n) {a b : Fin 3} (hab : a ≠ b) :
    (∑ x, lengthSq (curl A a b x)) ≤ 2 * energy A := by
  have he (x : Sites n) : curl A b a x = -curl A a b x := by unfold curl; abel
  have hp := oriented_pair_le hab (fun i j z => lengthSq (curl A i j z))
    (fun _ _ _ => trPair_nonneg _)
  have hm : energy A = faceSum (fun i j z => lengthSq (curl A i j z)) / 4 := rfl
  have hr : (∑ x, lengthSq (curl A b a x)) = ∑ x, lengthSq (curl A a b x) := by
    exact Finset.sum_congr rfl fun x _ => by rw [he,lengthSq_neg]
  rw [hr] at hp
  rw [hm]
  linarith

theorem face_le_energy (A : Potential n) {a b : Fin 3} (hab : a ≠ b) (x : Sites n) :
    lengthSq (curl A a b x) ≤ 2 * energy A :=
  le_trans (Finset.single_le_sum (f := fun z => lengthSq (curl A a b z))
    (fun _ _ => trPair_nonneg _) (Finset.mem_univ x)) (plane_le_energy A hab)

/-- Jedno dodatnie ograniczenie dla całego włókna nad czystym cechowaniem. -/
theorem uniform_gap {a b : Fin 3} (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    {t q : ℝ} (hp : 0 < t) (ht : t < Real.pi / 2)
    {B : Potential n} (hl : Lifts q (plateGauge a b t) 0 B) :
    (24 / 25 * t * Real.sin (2*t)) ^ 2 / 2 ≤ q ^ 2 * energy B := by
  have hu := hopf_su2 north_unit t
  have hw := hopf_su2 tilt_unit t
  obtain ⟨h1,h2,h3,h4⟩ := corner_edges hab ha hb hu hw hl
  have hs := rectangle_gap hp ht h1 h2 h3 h4
  have hm := hs.trans (mul_le_mul_of_nonneg_left (face_le_energy B hab 0) (sq_nonneg q))
  linarith

end SeedCore.V5.BchA
