import SeedCore.V5.Green.B8DeltaWeak
import SeedCore.V5.Green.B8DeltaStencil

/-!
The electric field of a positive unit charge, with the sign and factor
fixed by the negative gradient of the Newton potential. Its inverse
square magnitude is locally integrable in three dimensions.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

def coulombField (x : R3) := (1 / (4 * π * ‖x‖ ^ 3)) • x

def fieldReg (ε : ℝ) (a : Fin 3) (x : R3) :=
  x a / (4 * π * √(‖x‖ ^ 2 + ε ^ 2) ^ 3)

theorem coulombField_apply (x : R3) (a : Fin 3) :
    coulombField x a = x a / (4 * π * ‖x‖ ^ 3) := by
  rw [coulombField, PiLp.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div]

theorem coulombField_norm (x : R3) : ‖coulombField x‖ = 1 / (4 * π * ‖x‖ ^ 2) := by
  by_cases hx : x = 0
  · simp [hx, coulombField]
  rw [coulombField, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem coulombField_measurable : Measurable coulombField := by
  unfold coulombField
  fun_prop

theorem coulombField_continuousAt {x : R3} (hx : x ≠ 0) : ContinuousAt coulombField x := by
  have hu : ContinuousAt (fun y : R3 ↦ 1 / (4 * π * ‖y‖ ^ 3)) x :=
    ContinuousAt.div (f := fun _ ↦ (1 : ℝ)) (g := fun y : R3 ↦ 4 * π * ‖y‖ ^ 3)
      continuousAt_const (by fun_prop) (by positivity)
  exact hu.smul continuousAt_id

theorem coulombField_dilation {h : ℝ} (hh : 0 < h) (x : R3) (a : Fin 3) :
    coulombField (h • x) a = coulombField x a / h ^ 2 := by
  rw [coulombField_apply, coulombField_apply, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hh, mul_pow]
  by_cases hx : x = 0
  · simp [hx]
  field_simp

theorem coulombField_locallyIntegrable : LocallyIntegrable coulombField volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1 / (4 * π)) (α := 2)
    (by simp [R3]) (by norm_num [R3]) ?_ coulombField_measurable.aestronglyMeasurable
  filter_upwards with x
  rw [coulombField_norm, Real.rpow_neg (norm_nonneg x), Real.rpow_two]
  exact le_of_eq (by ring)

theorem fieldReg_zero (x : R3) (a : Fin 3) : fieldReg 0 a x = coulombField x a := by
  simp [fieldReg, coulombField_apply, Real.sqrt_sq (norm_nonneg x)]

theorem fieldReg_eq_along {ε : ℝ} (hε : 0 < ε) (a : Fin 3) :
    fieldReg ε a = -along (axes a) (greenReg ε) := by
  funext x
  rw [Pi.neg_apply, along_greenReg _ (by positivity), EuclideanSpace.inner_basisFun_real,
    neg_div, neg_neg, fieldReg]

theorem coulombField_eq_along {x : R3} (hx : x ≠ 0) (a : Fin 3) :
    coulombField x a = -along (axes a) green x := by
  rw [← fieldReg_zero, ← greenReg_zero, along_greenReg _ (by positivity),
    EuclideanSpace.inner_basisFun_real, neg_div, neg_neg, fieldReg]

theorem fieldReg_bound (ε : ℝ) (a : Fin 3) (x : R3) :
    ‖fieldReg ε a x‖ ≤ ‖coulombField x‖ := by
  by_cases hx : x = 0
  · simp [hx, fieldReg]
  refine le_trans ?_ (PiLp.norm_apply_le (coulombField x) a)
  have he : ‖x‖ ≤ √(‖x‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  rw [fieldReg, coulombField_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 4 * π * √(‖x‖ ^ 2 + ε ^ 2) ^ 3),
    abs_of_nonneg (by positivity : 0 ≤ 4 * π * ‖x‖ ^ 3)]
  gcongr

theorem fieldReg_tendsto {x : R3} (hx : x ≠ 0) (a : Fin 3) :
    Tendsto (fun ε : ℝ ↦ fieldReg ε a x) (𝓝 0) (𝓝 (coulombField x a)) := by
  rw [← fieldReg_zero]
  have h : ContinuousAt (fun ε : ℝ ↦ fieldReg ε a x) 0 :=
    ContinuousAt.div (f := fun _ ↦ x a) (g := fun ε ↦ 4 * π * √(‖x‖ ^ 2 + ε ^ 2) ^ 3)
      continuousAt_const (by fun_prop) (by positivity)
  exact h

end SeedCore.V5.B8Delta
