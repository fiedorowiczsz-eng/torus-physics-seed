import SeedCore.V5.YangMills.B1YMColor
import SeedCore.V5.Hydrogen.B6CoverExp

/-!
# Łącze macierzowe w konwencji SEED

Potencjał jest bezśladowy hermitowski. Znak plus w exp(iqA) jest znakiem
`embed` z L5. Zapis exp(−iqA) otrzymujemy przez podstawienie −q.
Surjektywność pochodzi z biegunowego rozkładu kwaternionów z 36A.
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

open SeedCore.L5_SO4Lie (su2 mem_su2 mem_su2_iff_hermitian)
open SeedCore.V5.B6Cover (SU2 expSU2 expSU2_val expSU2_surjective)

def link (q : ℝ) (A : Color) : Mat2 :=
  NormedSpace.exp (((q : ℂ) * Complex.I) • A.val)

theorem link_zero (q : ℝ) : link q 0 = 1 := by
  simp [link]

theorem link_neutral (A : Color) : link 0 A = 1 := by
  simp [link]

theorem link_sign (q : ℝ) (A : Color) : link (-q) A = link q (-A) := by
  simp [link]

/-- Zamiana konwencji hermitowskiej na antyhermitowską. -/
def skew (q : ℝ) (A : Color) : su2 :=
  ⟨((q : ℂ) * Complex.I) • A.val, (mem_su2 _).mpr ⟨by
    rw [conjTranspose_smul, herm, Complex.star_def, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_smul], by rw [trace_smul, traceless, smul_zero]⟩⟩

theorem su2_iff (U : Mat2) :
    U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ IsSU2Mat U := by
  rw [mem_specialUnitaryGroup_iff]
  constructor
  · rintro ⟨hU,hd⟩
    exact ⟨mem_unitaryGroup_iff'.mp hU, mem_unitaryGroup_iff.mp hU, hd⟩
  · exact fun h => ⟨mem_unitaryGroup_iff.mpr h.2.1, h.2.2⟩

theorem real_scale (t : ℝ) (M : Mat2) : t • M = (t : ℂ) • M := by
  ext i j : 2
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem link_su2 (q : ℝ) (A : Color) : IsSU2Mat (link q A) := by
  have he : (expSU2 (skew q A)).val = link q A := expSU2_val _
  rw [← he]
  exact (su2_iff _).mp (expSU2 (skew q A)).property

/-- Każde łącze ma co najmniej jeden logarytm, również w obu punktach centrum. -/
theorem link_surjective {q : ℝ} (hq : q ≠ 0) {U : Mat2} (hU : IsSU2Mat U) :
    ∃ A : Color, link q A = U := by
  obtain ⟨X,hX⟩ := expSU2_surjective ⟨U, (su2_iff _).mpr hU⟩
  let Y : Color := ⟨Complex.I • X.val, (mem_su2_iff_hermitian _).mp X.property⟩
  refine ⟨(-q⁻¹) • Y, ?_⟩
  have hid : (q : ℂ) * Complex.I * ((-q⁻¹ : ℝ) : ℂ) * Complex.I = 1 := by
    rw [Complex.ofReal_neg, Complex.ofReal_inv, mul_right_comm (q : ℂ), mul_assoc,
      Complex.I_mul_I, mul_neg, mul_one, mul_neg, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq),
      neg_neg]
  have h := congrArg (fun Z : SU2 => Z.val) hX
  rw [expSU2_val] at h
  rw [link, Submodule.coe_smul, real_scale]
  change NormedSpace.exp (((q : ℂ) * Complex.I) • (((-q⁻¹ : ℝ) : ℂ) • (Complex.I • X.val))) = U
  rw [smul_smul, smul_smul, hid, one_smul]
  exact h

theorem self_commutes_link (q : ℝ) (A : Color) : Commute A.val (link q A) :=
  ((Commute.refl A.val).smul_right ((q : ℂ) * Complex.I)).exp_right

theorem link_commutes {A : Color} {M : Mat2} (q : ℝ) (h : Commute A.val M) :
    Commute (link q A) M := (h.smul_left ((q : ℂ) * Complex.I)).exp_left

theorem link_add {A B : Color} (q : ℝ) (h : Commute A.val B.val) :
    link q (A + B) = link q A * link q B := by
  rw [link, Submodule.coe_add, smul_add, Matrix.exp_add_of_commute _ _
    ((h.smul_left _).smul_right _)]
  rfl

theorem link_conjugate {G : Mat2} (hg : IsUnitaryMat G) (q : ℝ) (A : Color) :
    link q (adj hg A) = G * link q A * Gᴴ := by
  let g : Mat2ˣ := ⟨G, Gᴴ, hg.2, hg.1⟩
  change NormedSpace.exp (((q : ℂ) * Complex.I) • (G * A.val * Gᴴ)) = _
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  exact Matrix.exp_units_conj g _

end SeedCore.V5.BchA
