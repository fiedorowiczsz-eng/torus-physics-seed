import SeedCore.V5.Hydrogen.B6CoverQuaternion
import SeedCore.L5_SO4Lie
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Eksponenta macierzowa SU(2) w konwencji SEED

Eksponenta każdego generatora z rzeczywistej su(2) należy do SU(2).
W drugą stronę rozkład biegunowy kwaternionu jednostkowego daje generator
dla każdej macierzy grupy, łącznie z obiema macierzami centralnymi.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

open SeedCore.L5_SO4Lie
open scoped Quaternion

/-- Kwaternion czysto urojony we współrzędnych generatorów −iσ/2. -/
def halfVector (v : V) : ℍ := ⟨0, v 0 / 2, v 1 / 2, v 2 / 2⟩

theorem quatMatrix_halfVector (v : V) : quatMatrix (halfVector v) = spin v := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatMatrix_apply, halfVector, spin] <;> ring

def spinQuat (X : su2) : ℍ := halfVector (readSpin X)

theorem spinQuat_re (X : su2) : (spinQuat X).re = 0 := rfl

theorem quatMatrix_spinQuat (X : su2) : quatMatrix (spinQuat X) = X.val := by
  rw [spinQuat, quatMatrix_halfVector, spin_read]

theorem spinQuat_spinEquiv (v : V) : spinQuat (spinEquiv v) = halfVector v := by
  apply quatMatrix_injective
  rw [quatMatrix_spinQuat, quatMatrix_halfVector]
  rfl

theorem exists_spinQuat (q : ℍ) (hq : q.re = 0) : ∃ X : su2, spinQuat X = q := by
  refine ⟨spinEquiv ![2 * q.imI, 2 * q.imJ, 2 * q.imK], ?_⟩
  rw [spinQuat_spinEquiv]
  ext <;> simp [halfVector, hq]

theorem quatMatrix_exp (q : ℍ) :
    quatMatrix (NormedSpace.exp q) = NormedSpace.exp (quatMatrix q) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp quatMatrix quatMatrix.toLinearMap.continuous_of_finiteDimensional q

/-- Eksponenta czysto urojonego generatora ma normę 1. -/
def expUnitQuat (X : su2) : UnitQuat :=
  ⟨NormedSpace.exp (spinQuat X), (mem_unitQuat_iff_norm _).mpr (by
    rw [Quaternion.norm_exp, spinQuat_re, NormedSpace.exp_zero, norm_one])⟩

/-- Eksponenta generatora su(2) jako element macierzowej grupy specjalnej. -/
def expSU2 (X : su2) : SU2 := toSU2 (expUnitQuat X)

@[simp] theorem expSU2_val (X : su2) : (expSU2 X).val = NormedSpace.exp X.val := by
  change quatMatrix (NormedSpace.exp (spinQuat X)) = _
  rw [quatMatrix_exp, quatMatrix_spinQuat]

@[simp] theorem toQuat_expSU2 (X : su2) : toQuat (expSU2 X) = expUnitQuat X :=
  toQuat_toSU2 _

/-- Oś jednostkowa części urojonej. Dla punktów skalarnych można wybrać I. -/
theorem exists_im_axis (q : ℍ) :
    ∃ a : ℍ, a.re = 0 ∧ ‖a‖ = 1 ∧ ‖q.im‖ • a = q.im := by
  by_cases h : q.im = 0
  · refine ⟨⟨0, 1, 0, 0⟩, rfl, ?_, by rw [h, norm_zero, zero_smul]⟩
    rw [← mem_unitQuat_iff_norm, mem_unitQuat_iff]
    simp [Quaternion.normSq_def']
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨‖q.im‖⁻¹ • q.im, ?_, ?_, ?_⟩
  · rw [Quaternion.re_smul, Quaternion.re_im, smul_zero]
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hn]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem exp_angle (a : ℍ) (ha : a.re = 0) (hn : ‖a‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    NormedSpace.exp (t • a) = ↑(Real.cos t) + Real.sin t • a := by
  rw [Quaternion.exp_of_re_eq_zero _ (by rw [Quaternion.re_smul, ha, smul_zero]),
    norm_smul, Real.norm_of_nonneg ht, hn, mul_one, smul_smul]
  by_cases h : t = 0
  · simp [h]
  · rw [div_mul_cancel₀ _ h]

theorem unitQuat_pythagoras (u : UnitQuat) :
    u.val.re ^ 2 + ‖u.val.im‖ ^ 2 = 1 := by
  have h := unitQuat_normSq u
  rw [Quaternion.normSq_def'] at h
  rw [sq ‖u.val.im‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
  linarith

theorem expUnitQuat_surjective : Function.Surjective expUnitQuat := by
  intro u
  obtain ⟨a, ha, hn, hu⟩ := exists_im_axis u.val
  have h := unitQuat_pythagoras u
  have hle : u.val.re ^ 2 ≤ 1 := by linarith [sq_nonneg ‖u.val.im‖]
  obtain ⟨hl, hr⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hle)
  have hs : Real.sin (Real.arccos u.val.re) = ‖u.val.im‖ := by
    rw [Real.sin_arccos, show 1 - u.val.re ^ 2 = ‖u.val.im‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨X, hX⟩ := exists_spinQuat (Real.arccos u.val.re • a) (by
    rw [Quaternion.re_smul, ha, smul_zero])
  refine ⟨X, Subtype.ext ?_⟩
  change NormedSpace.exp (spinQuat X) = u.val
  rw [hX, exp_angle a ha hn _ (Real.arccos_nonneg _), hs, hu, Real.cos_arccos hl hr,
    Quaternion.re_add_im]

theorem expSU2_surjective : Function.Surjective expSU2 :=
  toSU2.surjective.comp expUnitQuat_surjective

end SeedCore.V5.B6Cover
