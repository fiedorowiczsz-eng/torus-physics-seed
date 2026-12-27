import SeedCore.V5.Green.B8DeltaWeak
import Mathlib.Analysis.Calculus.MeanValue

/-!
Quantitative approximation to the point charge. The absolute first moment
is exactly 2ε. It controls weak errors for compact tests with a bounded
first derivative, also when the values of the tests are complex.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

def momentPrimitive (r : ℝ) : ℝ :=
  (1 / (√(r ^ 2 + 1)) ^ 3 - 3 / √(r ^ 2 + 1)) / (4 * π)

theorem momentPrimitive_hasDerivAt (r : ℝ) :
    HasDerivAt momentPrimitive (r ^ 2 * (sourceProfile 1 r * r)) r := by
  have hs : 0 < r ^ 2 + 1 := by positivity
  have hd := (((hasDerivAt_id' r).fun_pow 2).add_const 1).sqrt hs.ne'
  have hu := (hasDerivAt_const r (1 : ℝ)).fun_div (hd.fun_pow 3) (by positivity)
  have hv := (hasDerivAt_const r (3 : ℝ)).fun_div hd (by positivity)
  unfold momentPrimitive sourceProfile
  convert (hu.sub hv).div_const (4 * π) using 1
  norm_num
  have hsq := sq_sqrt hs.le
  field_simp
  ring_nf
  rw [add_comm 1 (r ^ 2), hsq]
  ring

theorem momentPrimitive_tendsto : Tendsto momentPrimitive atTop (𝓝 0) := by
  have hu : Tendsto (fun r : ℝ ↦ √(r ^ 2 + 1)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_id
    intro r
    exact le_sqrt_of_sq_le (le_add_of_nonneg_right zero_le_one)
  have hv : Tendsto (fun r : ℝ ↦ (√(r ^ 2 + 1)) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (n := 3) (by decide)).comp hu
  have he := ((hv.const_div_atTop 1).sub (hu.const_div_atTop 3)).div_const (4 * π)
  rw [sub_zero, zero_div] at he
  exact he

theorem integral_source_one_norm : (∫ x, source 1 x * ‖x‖) = 2 := by
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (g := momentPrimitive) (g' := fun r ↦ r ^ 2 * (sourceProfile 1 r * r))
    (fun r _ ↦ momentPrimitive_hasDerivAt r)
    (fun r hr ↦ by have : 0 < r := hr; unfold sourceProfile; positivity) momentPrimitive_tendsto
  unfold source
  rw [integral_radial (fun r ↦ sourceProfile 1 r * r), he]
  norm_num [momentPrimitive]
  field_simp

variable {ε : ℝ}

theorem integral_source_norm (hε : 0 < ε) : (∫ x, source ε x * ‖x‖) = 2 * ε := by
  have he := integral_source_rescale hε (fun x ↦ ‖x‖)
  simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hε] at he
  rw [he]
  simp_rw [mul_left_comm (source 1 _) ε]
  rw [integral_const_mul, integral_source_one_norm, mul_comm]

theorem integrable_source_norm (hε : 0 < ε) :
    Integrable (fun x ↦ source ε x * ‖x‖) volume :=
  Integrable.of_integral_ne_zero (by rw [integral_source_norm hε]; positivity)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {φ : R3 → F}

theorem source_error (hε : 0 < ε) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {C : ℝ} (hb : ∀ x, ‖φ x - φ 0‖ ≤ C * ‖x‖) :
    ‖(∫ x, source ε x • φ x) - φ 0‖ ≤ 2 * ε * C := by
  have hi := integrable_source hε
  have hu : Integrable (fun x ↦ source ε x • φ x) volume :=
    hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc
  have he : (∫ x, source ε x • φ 0) = φ 0 := by
    rw [integral_smul_const, integral_source hε, one_smul]
  rw [← he, ← integral_sub hu (hi.smul_const (φ 0))]
  refine (norm_integral_le_of_norm_le ((integrable_source_norm hε).mul_const C) ?_).trans_eq ?_
  · filter_upwards with x
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (source_nonneg ε x), mul_assoc,
      mul_comm ‖x‖ C]
    exact mul_le_mul_of_nonneg_left (hb x) (source_nonneg ε x)
  · rw [integral_mul_const, integral_source_norm hε]

/-- First-order weak error for every compact C² test. -/
theorem greenReg_weak_rate (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ‖(∫ x, greenReg ε x • (-(Δ φ x))) - φ 0‖ ≤ C * ε := by
  obtain ⟨B, hb⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv (by norm_num))
  have hB := (norm_nonneg _).trans (hb 0)
  refine ⟨2 * B, by positivity, ?_⟩
  intro ε hε
  rw [integral_greenReg_neg_laplacian hε hφ hc, mul_right_comm]
  apply source_error hε hφ.continuous hc
  intro x
  have hu := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hφ.differentiable (by norm_num) y) (fun y _ ↦ hb y)
    (mem_univ (0 : R3)) (mem_univ x)
  rwa [sub_zero] at hu

end SeedCore.V5.B8Delta
