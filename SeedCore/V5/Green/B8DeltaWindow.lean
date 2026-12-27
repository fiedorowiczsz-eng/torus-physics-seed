import SeedCore.V5.Green.B8DeltaAsymptotic

/-!
A uniform formulation of the asymptotic formula. The two inequalities
on the displacement express separation from the lattice spacing and
from the lattice period. There is no restriction on the direction.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem pointGreen_window {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ k : ℕ, ∀ i : Cube k, A ≤ ‖grid 1 i‖ → A * ‖grid 1 i‖ ≤ k →
      |‖grid 1 i‖ * pointGreen k i - 1 / (4 * π)| ≤ ε := by
  by_contra! hn
  have he (n : ℕ) := hn ((n : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose k i hi using he
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n ↦ ‖grid 1 (i n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hi n).1) ht
  have hw : Tendsto (fun n ↦ (k n : ℝ) / ‖grid 1 (i n)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) ht
    have hu : 0 < ‖grid 1 (i n)‖ := lt_of_lt_of_le (by positivity) (hi n).1
    exact (le_div_iff₀ hu).mpr (hi n).2.1
  obtain ⟨n, hn'⟩ := (Metric.tendsto_nhds.mp (pointGreen_radial_limit i hr hw) ε hε).exists
  rw [Real.dist_eq] at hn'
  exact (hi n).2.2.not_ge hn'.le

theorem scaledGreen_window {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ i : Cube k,
      A * h ≤ ‖grid h i‖ → A * ‖grid h i‖ ≤ (k : ℝ) * h →
        |‖grid h i‖ * scaledGreen h i - 1 / (4 * π)| ≤ ε := by
  obtain ⟨A, hA, hu⟩ := pointGreen_window hε
  refine ⟨A, hA, ?_⟩
  intro k h hh i hi hk
  rw [norm_grid_rescale, abs_of_pos hh, mul_comm h] at hi hk ⊢
  rw [← mul_assoc] at hk
  rw [scaledGreen, mul_assoc, mul_div_cancel₀ _ hh.ne']
  exact hu k i ((mul_le_mul_iff_left₀ hh).mp hi) ((mul_le_mul_iff_left₀ hh).mp hk)

end SeedCore.V5.B8Delta
