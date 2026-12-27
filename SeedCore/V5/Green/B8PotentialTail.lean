import SeedCore.V5.Green.B8SingleGrid

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



variable {f g : X → ℝ} {B R C : ℝ} {x : X}

theorem far_bound (hf : Integrable f) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ B)
    (hg : ∀ y, ‖y‖ ≤ B → |g (x-y)| ≤ C) :
    |potential g f x| ≤ C * ∫ y, ‖f y‖ := by
  rw [potential,← integral_sub_left_eq_self _ volume x,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul C) (Eventually.of_forall fun y => ?_)
  rw [sub_sub_cancel,norm_mul]
  by_cases hz : f y = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (hg y (hs y hz)) (norm_nonneg _)

theorem coulomb_far (hf : Integrable f) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ B)
    (hr : 0 < R) (hx : R+B ≤ ‖x‖) :
    |potential coulomb f x| ≤ (1/(4*π)/R) * ∫ y, ‖f y‖ := by
  apply far_bound hf hs
  intro y hy
  have he : R ≤ ‖x-y‖ := by linarith [norm_sub_norm_le x y]
  rw [coulomb,abs_of_nonneg (by positivity),← div_mul_eq_div_div]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left he (by positivity))

end SeedCore.V5.B8PhysicalGreen
