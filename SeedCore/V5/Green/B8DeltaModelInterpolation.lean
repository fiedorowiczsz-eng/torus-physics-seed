import SeedCore.V5.Green.B8DeltaGridPole
import SeedCore.V5.Green.B8DeltaUnitRegular

/-!
Comparison between a sample of the continuous model and a nearby
off-pole value. The grid sample may be on a seam or at the pole itself.
-/

set_option autoImplicit false

noncomputable section

open Real Set Metric

namespace SeedCore.V5.B8Delta

variable {h : ℝ} {k : ℕ} {x y : R3}

theorem green_interpolation (hh : 0 < h) (hx : integralGrid h x)
    (hy : y ≠ 0) (hd : ‖x - y‖ ≤ 2 * h) :
    |green x - green y| * ‖y‖ ^ 2 ≤ 6 / (4 * π) * h := by
  have hp := norm_pos_iff.mpr hy
  have hu := (abs_norm_sub_norm_le x y).trans hd
  by_cases hn : x = 0
  · subst x
    rw [zero_sub, norm_neg] at hd
    rw [show green 0 = 0 by simp [green], zero_sub, abs_neg, abs_of_nonneg (green_nonneg y)]
    calc
      _ = ‖y‖ / (4 * π) := by rw [green]; field_simp
      _ ≤ _ := by rw [div_mul_eq_mul_div]; gcongr; linarith
  have hq := norm_pos_iff.mpr hn
  have hb : ‖y‖ ≤ 3 * ‖x‖ := by linarith [(abs_le.mp hu).1, hx.norm_lower hh hn]
  rw [show green x - green y = (‖y‖ - ‖x‖) / (4 * π * ‖x‖ * ‖y‖) by
    unfold green; field_simp, abs_div, abs_of_pos (by positivity : 0 < 4 * π * ‖x‖ * ‖y‖),
    abs_sub_comm]
  calc
    _ = |‖x‖ - ‖y‖| * ‖y‖ / (4 * π * ‖x‖) := by field_simp
    _ ≤ (2 * h) * (3 * ‖x‖) / (4 * π * ‖x‖) := by gcongr
    _ = _ := by field_simp; norm_num

theorem unitRegular_lipschitz :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |unitRegular x - unitRegular y| ≤ B * ‖x - y‖ := by
  obtain ⟨B, hb⟩ := (unitRegular_compact.fderiv ℝ).exists_bound_of_continuous
    (unitRegular_contDiff.continuous_fderiv (by norm_num))
  refine ⟨B, (norm_nonneg _).trans (hb 0), fun x y ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ unitRegular_contDiff.differentiable (by norm_num) z) (fun z _ ↦ hb z)
    (mem_univ y) (mem_univ x)

theorem unit_interior_norm (hy : y ∈ periodInterior 1) : ‖y‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    periodCell_subset_closedBall 1 (mem_periodCell_of_abs_lt hy)

theorem periodicGreen_interpolation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ((k : ℝ) + 1) * h = 1 →
      ∀ p : Cube k, ∀ y : R3, y ∈ periodInterior 1 → y ≠ 0 → ‖grid h p - y‖ ≤ 2 * h →
        |periodicGreen 1 (grid h p) - torusGreen 1 y| * ‖y‖ ^ 2 ≤ C * h := by
  obtain ⟨B, hb, hB⟩ := unitRegular_lipschitz
  refine ⟨6 / (4 * π) + 2 * B, by positivity, ?_⟩
  intro k h hh hw p y hy hn hd
  have hx : ∀ a, |grid h p a| < 3 / 4 := fun a ↦ by linarith [grid_in_closed_period hh hw p a]
  have hy' : ∀ a, |y a| < 3 / 4 := fun a ↦ by linarith [hy a]
  rw [← periodicGreen_eq one_pos hy hn, periodicGreen_unit_eq hx, periodicGreen_unit_eq hy',
    add_sub_add_comm, add_mul (6 / (4 * π)) (2 * B)]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [add_mul]
  refine add_le_add (green_interpolation hh (integralGrid_grid h p) hn hd) ?_
  have he := (hB _ _).trans (mul_le_mul_of_nonneg_left hd hb)
  refine (mul_le_mul he (pow_le_one₀ (norm_nonneg _) (unit_interior_norm hy))
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

end SeedCore.V5.B8Delta
