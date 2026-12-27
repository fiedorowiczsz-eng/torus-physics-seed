import SeedCore.V5.Green.B8DeltaAsymptotic
import SeedCore.V5.Green.B8DeltaRadialBound

/-!
Physical interpolation of the SEED point charge by constants on half-open
cells. A single pointwise bound holds globally in physical space,
even in the singular cell away from its vertex.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

def cellPotential (k : ℕ) (h : ℝ) : R3 → ℝ :=
  cellField (k := k) h (scaledGreen h)

theorem measurable_cellPotential (k : ℕ) (h : ℝ) : Measurable (cellPotential k h) := by
  unfold cellPotential cellField
  exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.indicator (measurableSet_cell h i)

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {x : R3}

theorem cellPotential_tendsto (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (hx : x ≠ 0) :
    Tendsto (fun j ↦ cellPotential (k j) (h j) x) l (𝓝 (green x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hu⟩ := scaledGreen_near hh hL hx hε
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    (hh.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos hδ)),
    (half_width_tendsto hh hL).eventually (eventually_ge_atTop ‖x‖), hu] with j hj hj' hkj he
  change 0 < h j at hj
  change h j < δ / 2 at hj'
  change ‖x‖ ≤ (↑(k j / 2) : ℝ) * h j at hkj
  obtain ⟨i, hi⟩ := cell_exists hj hkj
  rw [Real.dist_eq, cellPotential, cellField_eq hj _ hi]
  exact he i (by linarith [cell_distance hj hi])

theorem cellPotential_bound (k : ℕ) {h : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    |cellPotential k h x| ≤ greenConstant / ‖x‖ := by
  by_cases he : ∃ i : Cube k, x ∈ cell h i
  · obtain ⟨i, hi⟩ := he
    have hu := norm_sub_norm_le x (grid h i)
    rw [norm_sub_rev] at hu
    have hv : ‖x‖ ≤ ‖grid h i‖ + 2 * h := by linarith [cell_distance hh hi]
    rw [cellPotential, cellField_eq hh _ hi, le_div_iff₀ (norm_pos_iff.mpr hx)]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans (scaledGreen_radial_bound hh i)
  · have hz : cellPotential k h x = 0 := by
      unfold cellPotential cellField
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun hi ↦ he ⟨i, hi⟩) _
    rw [hz, abs_zero]
    exact div_nonneg greenConstant_pos.le (norm_nonneg _)

theorem cellPotential_error_bound (k : ℕ) {h : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    ‖cellPotential k h x - green x‖ ≤ (greenConstant + 1 / (4 * π)) / ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add (cellPotential_bound k hh hx) (le_of_eq
    (abs_of_nonneg (green_nonneg x)))).trans_eq (by unfold green; ring))

/-- Uniform convergence over all vertices outside a fixed positive radius,
including vertices on the seams of the growing cubes. -/
theorem scaledGreen_uniform_away (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ i : Cube (k j), δ ≤ ‖grid (h j) i‖ →
      |scaledGreen (h j) i - green (grid (h j) i)| < ε := by
  let R := (greenConstant + 1 / (4 * π)) / ε
  let S := Metric.closedBall (0 : R3) R ∩ {y : R3 | δ ≤ ‖y‖}
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hz : (0 : R3) ∉ S := fun hs ↦ hδ.not_ge (by simpa using hs.2)
  filter_upwards [hh.eventually self_mem_nhdsWithin, scaledGreen_uniform hh hL hS hz hε]
    with j hj hu
  change 0 < h j at hj
  intro i hi
  by_cases hr : ‖grid (h j) i‖ ≤ R
  · exact hu i ⟨by rwa [Metric.mem_closedBall, dist_zero_right], hi⟩
  have hp := hδ.trans_le hi
  have hb : |scaledGreen (h j) i| ≤ greenConstant / ‖grid (h j) i‖ := by
    rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity :
      0 ≤ 2 * h j)) (abs_nonneg _)).trans (scaledGreen_radial_bound hj i)
  refine (abs_sub _ _).trans_lt ((add_le_add hb
    (le_of_eq (abs_of_nonneg (green_nonneg _)))).trans_lt ?_)
  rw [green, show 1 / (4 * π * ‖grid (h j) i‖) = 1 / (4 * π) / ‖grid (h j) i‖ by ring,
    ← add_div, div_lt_iff₀' hp]
  exact (div_lt_iff₀ hε).mp (not_le.mp hr)

end SeedCore.V5.B8Delta
