import SeedCore.V5.Green.B8DeltaElectricBound
import SeedCore.V5.Green.B8DeltaElectricLp

/-!
Assemble the three outgoing SEED links into one vector and keep it
constant on the cell with that node as lower corner. No singular cell
is removed. All interpolants vanish outside the finite grid.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Real Metric
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ} {x : R3}

def cellElectric (k : ℕ) (h : ℝ) (x : R3) : R3 :=
  ∑ i : Cube k, (cell h i).indicator (fun _ ↦ electricVector h (center k) i) x

theorem memLp_cellElectric (k : ℕ) (h : ℝ) (p : ℝ≥0∞) : MemLp (cellElectric k h) p volume := by
  unfold cellElectric
  refine memLp_finsetSum _ fun i _ ↦ ?_
  exact memLp_indicator_const p (measurableSet_cell h i).nullMeasurableSet _
    (.inr (by rw [volume_cell]; finiteness))

theorem measurable_cellElectric (k : ℕ) (h : ℝ) : Measurable (cellElectric k h) := by
  unfold cellElectric
  exact Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.indicator (measurableSet_cell h i)

theorem cellElectric_eq (hh : 0 < h) {i : Cube k} (hi : x ∈ cell h i) :
    cellElectric k h x = electricVector h (center k) i := by
  rw [cellElectric, Finset.sum_eq_single i]
  · exact indicator_of_mem hi _
  · intro j _ hj
    exact indicator_of_notMem (fun hj' ↦ hj (cell_unique hh hj' hi)) _
  · simp

theorem cellElectric_bound (k : ℕ) (hh : 0 < h) (hx : x ≠ 0) :
    ‖cellElectric k h x‖ ≤ 2 * electricBound / ‖x‖ ^ 2 := by
  have hb := electricBound_pos
  by_cases hu : ∃ i : Cube k, x ∈ cell h i
  · obtain ⟨i, hi⟩ := hu
    have hc := norm_sub_norm_le x (grid h i)
    rw [norm_sub_rev] at hc
    have he : ‖x‖ ≤ separation h (center k) i + 2 * h := by
      rw [separation, displacement, sub_self, zero_add]
      linarith [cell_distance hh hi]
    rw [cellElectric_eq hh hi, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) (norm_nonneg _)).trans
      (electricVector_radial_bound hh _ _)
  · have hz : cellElectric k h x = 0 := by
      exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hi ↦ hu ⟨i, hi⟩) _
    rw [hz, norm_zero]
    positivity

theorem cellElectric_error_bound (k : ℕ) (hh : 0 < h) (hx : x ≠ 0) :
    ‖cellElectric k h x - coulombField x‖ ≤ (2 * electricBound + 1 / (4 * π)) / ‖x‖ ^ 2 := by
  refine (norm_sub_le _ _).trans ((add_le_add (cellElectric_bound k hh hx) le_rfl).trans_eq ?_)
  rw [coulombField_norm, add_div, div_div]

theorem cellElectric_memLp_iff {p : ℝ≥0∞} {R : ℝ} (hR : 0 < R) (hp : p ≠ 0) (ht : p ≠ ∞)
    (k : ℕ) (h : ℝ) :
    MemLp (cellElectric k h - coulombField) p (volume.restrict (ball (0 : R3) R)) ↔
      p.toReal < 3 / 2 :=
  memLp_field_difference_iff (memLp_cellElectric k h p) hR hp ht

theorem cellElectric_not_global_Lp {p : ℝ≥0∞} (hp : p ≠ 0) (ht : p ≠ ∞) (k : ℕ) (h : ℝ) :
    ¬ MemLp (cellElectric k h - coulombField) p volume := by
  intro hi
  apply not_memLp_coulombField hp ht
  simpa only [sub_sub_cancel] using (memLp_cellElectric k h p).sub hi

end SeedCore.V5.B8Delta
