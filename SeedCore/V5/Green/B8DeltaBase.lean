import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The free-space kernel on Euclidean three-space and its regularizations.
All integrals below use the canonical Euclidean volume. Division by zero in
the formula for the singular kernel only sets its value at a null singleton.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Fundamental solution for the positive Laplacian on three-space. -/
def green (x : R3) : ℝ := 1 / (4 * π * ‖x‖)

/-- Regularization of the free-space Green function. -/
def greenReg (ε : ℝ) (x : R3) : ℝ :=
  1 / (4 * π * √(‖x‖ ^ 2 + ε ^ 2))

/-- Radial density of the regularized source with respect to volume. -/
def sourceProfile (ε r : ℝ) : ℝ :=
  3 * ε ^ 2 / (4 * π * √(r ^ 2 + ε ^ 2) ^ 5)

/-- The regularized charge distribution. -/
def source (ε : ℝ) (x : R3) : ℝ := sourceProfile ε ‖x‖

theorem green_nonneg (x : R3) : 0 ≤ green x := by
  unfold green
  positivity

theorem green_pos {x : R3} (hx : x ≠ 0) : 0 < green x := by
  unfold green
  positivity

theorem greenReg_nonneg (ε : ℝ) (x : R3) : 0 ≤ greenReg ε x := by
  unfold greenReg
  positivity

theorem source_nonneg (ε : ℝ) (x : R3) : 0 ≤ source ε x := by
  unfold source sourceProfile
  positivity

@[simp] theorem greenReg_zero : greenReg 0 = green := by
  funext x
  simp [greenReg, green, Real.sqrt_sq (norm_nonneg x)]

theorem greenReg_le_green (ε : ℝ) {x : R3} (hx : x ≠ 0) :
    greenReg ε x ≤ green x := by
  unfold greenReg green
  apply one_div_le_one_div_of_le (by positivity)
  have h : ‖x‖ ≤ √(‖x‖ ^ 2 + ε ^ 2) := by
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem green_locallyIntegrable : LocallyIntegrable green volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1 / (4 * π)) (α := 1)
    (by simp [R3]) (by norm_num [R3]) ?_ ?_
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (green_nonneg x),
      Real.rpow_neg (norm_nonneg x), Real.rpow_one]
    unfold green
    exact le_of_eq (by ring)
  · exact (show Measurable green by unfold green; fun_prop).aestronglyMeasurable

theorem greenReg_tendsto {x : R3} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ greenReg ε x) (𝓝 0) (𝓝 (green x)) := by
  rw [← greenReg_zero]
  have h : ContinuousAt (fun ε : ℝ ↦ greenReg ε x) 0 := by
    have hg : Continuous (fun ε : ℝ ↦ 4 * π * √(‖x‖ ^ 2 + ε ^ 2)) := by fun_prop
    have hg0 : 4 * π * √(‖x‖ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by positivity
    exact ContinuousAt.div (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun ε : ℝ ↦ 4 * π * √(‖x‖ ^ 2 + ε ^ 2))
      continuousAt_const hg.continuousAt hg0
  exact h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : R3 → F}

theorem integrable_green_smul (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ green x • φ x) volume :=
  green_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc

/-- Weak convergence of the potentials, with no regularity needed beyond
continuity and compact support of the test function. -/
theorem tendsto_integral_greenReg_smul (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, greenReg ε x • φ x) (𝓝 0) (𝓝 (∫ x, green x • φ x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖green x • φ x‖)
    ?_ ?_ (integrable_green_smul hφ hc).norm ?_
  · filter_upwards with ε
    exact (show Measurable (greenReg ε) by unfold greenReg; fun_prop).aestronglyMeasurable.smul
      hφ.aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards [volume.ae_ne (0 : R3)] with x hx
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (greenReg_nonneg ε x), abs_of_nonneg (green_nonneg x)]
    exact mul_le_mul_of_nonneg_right (greenReg_le_green ε hx) (norm_nonneg _)
  · filter_upwards [volume.ae_ne (0 : R3)] with x hx
    exact (greenReg_tendsto hx).smul tendsto_const_nhds

end SeedCore.V5.B8Delta
