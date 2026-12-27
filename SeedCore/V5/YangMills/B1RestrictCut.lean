import SeedCore.V5.YangMills.B1RestrictNoGo
import SeedCore.V5.YangMills.B1RestrictGauss
import SeedCore.V5.YangMills.B1RestrictTangent
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Ostra granica gałęzi

Każda energia zwartych łączy, która odtwarza kwadratową energię na całej
domkniętej gałęzi, traci różniczkowalność na pewnej gładkiej wariacji w grupie.
W punkcie cięcia dwa dozwolone podniesienia mają przeciwne siły.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

theorem cusp_incompatible {f : ℝ → ℝ} {e : ℝ} (he : e ≠ 0)
    (hL : ∀ t ∈ Set.Icc (-1 : ℝ) 0, f t = (t + 1) ^ 2 * e)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = (t - 1) ^ 2 * e) :
    ¬DifferentiableAt ℝ f 0 := by
  intro hd
  have hl : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := by simp
  have hr : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have hl' : HasDerivWithinAt (fun t : ℝ => (t + 1) ^ 2 * e) (deriv f 0)
      (Set.Icc (-1) 0) 0 :=
    hd.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun x hx => (hL x hx).symm) hl
  have hr' : HasDerivWithinAt (fun t : ℝ => (t - 1) ^ 2 * e) (deriv f 0)
      (Set.Icc 0 1) 0 :=
    hd.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun x hx => (hR x hx).symm) hr
  have h₁ := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 hl).eq_deriv _ hl'
    ((((hasDerivAt_id' (0 : ℝ)).add_const 1).fun_pow 2).mul_const e).hasDerivWithinAt
  have h₂ := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 hr).eq_deriv _ hr'
    ((((hasDerivAt_id' (0 : ℝ)).sub_const 1).fun_pow 2).mul_const e).hasDerivWithinAt
  apply he
  norm_num at h₁ h₂
  linarith

variable [∀ a, NeZero (n a)]

theorem spike_flux_bound (a i j : Fin 3) (y x : Sites n) (q c : ℝ) :
    |q * flux (spike a y c) i j x| ≤ |q * c| := by
  by_cases he : i = j
  · subst j
    have hh : flux (spike a y c) i i x = 0 := by linarith [flux_skew (spike a y c) i i x]
    rw [hh, mul_zero, abs_zero]
    exact abs_nonneg _
  by_cases hi : i = a
  · have hj : j ≠ a := fun hj => he (hi.trans hj.symm)
    simp only [flux, spike, hi, hj, false_and, ite_false, true_and, add_zero, sub_zero]
    split_ifs <;> simp <;> positivity
  · simp only [flux, spike, hi, false_and, ite_false, zero_add, sub_zero]
    split_ifs <;> simp <;> positivity

theorem flux_scale (A : LinkArray n) (c : ℝ) (i j : Fin 3) (x : Sites n) :
    flux (c • A) i j x = c * flux A i j x := by
  simp only [flux, Pi.smul_apply, smul_eq_mul]
  ring

theorem magnetic_energy_scale (A : LinkArray n) (c : ℝ) :
    emEnergy (c • A) 0 = c ^ 2 * emEnergy A 0 := by
  rw [emEnergy_faces, emEnergy_faces]
  simp only [linkPair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_div, zero_add,
    flux_scale, mul_pow, faceSum, ← Finset.mul_sum, mul_div_assoc]

def closedBranch (q : ℝ) (A : LinkArray n) : Prop :=
  ∀ a b x, |q * flux A a b x| ≤ Real.pi

theorem closed_scale {T : LinkArray n} (hc : closedBranch q T) {c : ℝ}
    (h : |c| ≤ 1) : closedBranch q (c • T) := by
  intro i j x
  rw [flux_scale, mul_left_comm, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (hc i j x)

theorem cut_lifts (hu : normSq u = 1) (hq : q ≠ 0) {b : Fin 3} (hb : 1 < n b) :
    ∃ T : LinkArray n, closedBranch q T ∧ (∃ i, q * flux T i b 0 = Real.pi) ∧
      (∀ t : ℝ, embed u q ((t + 1) • T) = embed u q ((t - 1) • T)) ∧
      magnetic T ≠ magnetic (-T) ∧ emEnergy T 0 ≠ 0 := by
  obtain ⟨a,ha⟩ := other_axis b
  let T := spike a (0 : Sites n) (Real.pi / q)
  have he : q * (Real.pi / q) = Real.pi := by field_simp
  have hf : q * flux T a b 0 = Real.pi := by rw [spike_flux ha hb, he]
  have hn : flux T ≠ 0 := by
    intro hz
    rw [hz, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, mul_zero] at hf
    exact Real.pi_ne_zero hf.symm
  refine ⟨T,?_,⟨a,hf⟩,?_,?_,mt (magnetic_energy_zero_iff T).mp hn⟩
  · intro i j x
    exact (spike_flux_bound a i j 0 x q (Real.pi / q)).trans
      (by rw [he, abs_of_pos Real.pi_pos])
  · intro t
    apply (embed_eq_iff_mod hu _ _ _).mpr
    intro i x
    by_cases h : i = a ∧ x = 0
    · refine ⟨1, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, T, spike, ite_eq_left h, Int.cast_one, mul_one]
      linear_combination 2 * he
    · exact ⟨0, by simp [T, spike, h]⟩
  · intro hh
    have h := (magnetic_eq_iff T (-T)).mp hh
    rw [flux_neg] at h
    apply hn
    funext i j x
    have hs := congrFun (congrFun (congrFun h i) j) x
    simp only [Pi.neg_apply] at hs
    simp only [Pi.zero_apply]
    linarith

omit [∀ a, NeZero (n a)] in
/-- Jedna rodzina rzeczywistych wariacji realizuje obie strony punktu cięcia. -/
theorem cut_left_path (hu : normSq u = 1) (q : ℝ) (T : LinkArray n) :
    LeftPath (embed u q T) (axisLinks u (q • T))
      (fun t : ℝ => embed u q ((t + 1) • T)) := by
  refine ⟨by simp,fun _ a x => (embed_stabilizes hu q _ a x).1,?_⟩
  intro a x
  have h : HasDerivAt (fun t : ℝ => q * ((t + 1) * T a x)) (q * T a x) 0 := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' (0 : ℝ)).add_const 1).mul_const (T a x)).const_mul q)
  have hh := hopf_rate hu h
  rw [zero_add, one_mul, mul_comm _ Complex.I] at hh
  rw [axisLinks, axisSite, Matrix.smul_mul, smul_smul]
  exact hh

/-- Przeszkoda dla dowolnej zwartej energii, bez narzucania jej wzoru
poza obrazem stabilizatora. -/
theorem energy_nondiff_at_cut (hu : normSq u = 1) (hq : q ≠ 0)
    {b : Fin 3} (hb : 1 < n b) (W : NonAbelianLinks n 2 → ℝ)
    (hw : ∀ T, closedBranch q T → W (embed u q T) = emEnergy T 0) :
    ∃ (T : LinkArray n) (K : NonAbelianLinks n 2) (γ : ℝ → NonAbelianLinks n 2),
      closedBranch q T ∧ (∃ i, q * flux T i b 0 = Real.pi) ∧
      AlgLinks K ∧ LeftPath (embed u q T) K γ ∧ ¬DifferentiableAt ℝ (fun t => W (γ t)) 0 := by
  obtain ⟨T,hc,hp,he,_,hn⟩ := cut_lifts hu hq hb
  refine ⟨T,axisLinks u (q • T),fun t => embed u q ((t + 1) • T),hc,hp,
    fun a x => axisSite_alg u ((q • T) a) x,cut_left_path hu q T,
    cusp_incompatible hn ?_ ?_⟩
  · rintro t ⟨ht,ht'⟩
    rw [hw _ (closed_scale (c := t + 1) hc (by rw [abs_le]; constructor <;> linarith)), magnetic_energy_scale]
  · rintro t ⟨ht,ht'⟩
    change W (embed u q ((t + 1) • T)) = _
    rw [he, hw _ (closed_scale (c := t - 1) hc (by rw [abs_le]; constructor <;> linarith)), magnetic_energy_scale]

end SeedCore.V5.B1Restrict
