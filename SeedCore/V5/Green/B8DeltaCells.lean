import SeedCore.V5.Green.B8DeltaGrid
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Physical volume of a grid cell and normalization of averages of compact
tests. Half-open cubes settle the boundary convention without any overlap.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory WithLp Set Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ} {x : R3} {i j : Cube k}

def cellBox (h : ℝ) (i : Cube k) : Set (Fin 3 → ℝ) :=
  Set.pi univ (fun a ↦ Ico (grid h i a) (grid h i a + h))

def cell (h : ℝ) (i : Cube k) : Set R3 := ofLp ⁻¹' cellBox h i

theorem mem_cell : x ∈ cell h i ↔ ∀ a, grid h i a ≤ x a ∧ x a < grid h i a + h := by
  simp [cell, cellBox, Set.mem_pi]

theorem measurableSet_cellBox (h : ℝ) (i : Cube k) : MeasurableSet (cellBox h i) :=
  MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ico

theorem measurableSet_cell (h : ℝ) (i : Cube k) : MeasurableSet (cell h i) :=
  (measurableSet_cellBox h i).preimage (PiLp.volume_preserving_ofLp _).measurable

theorem volume_cell (h : ℝ) (i : Cube k) : volume (cell h i) = ENNReal.ofReal h ^ 3 := by
  rw [cell, ← Measure.map_apply (PiLp.volume_preserving_ofLp _).measurable
    (measurableSet_cellBox h i), (PiLp.volume_preserving_ofLp _).map_eq]
  simp [cellBox, volume_pi_pi, Real.volume_Ico]

theorem cell_unique (hh : 0 < h) (hi : x ∈ cell h i) (hj : x ∈ cell h j) : i = j := by
  have he {p q : Cube k} (hp : x ∈ cell h p) (hq : x ∈ cell h q) (a : Fin 3) :
      (p a).val ≤ (q a).val := by
    by_contra! hlt
    have hu : (↑(q a).val : ℝ) + 1 ≤ (p a).val := by
      exact_mod_cast (show (q a).val + 1 ≤ (p a).val from hlt)
    have h₁ := (mem_cell.mp hp a).1
    have h₂ := (mem_cell.mp hq a).2
    rw [grid_apply] at h₁ h₂
    linarith [mul_le_mul_of_nonneg_left hu hh.le]
  exact funext fun a ↦ Fin.ext (le_antisymm (he hi hj a) (he hj hi a))

theorem cell_exists (hh : 0 < h) (hx : ‖x‖ ≤ ((k / 2 : ℕ) : ℝ) * h) :
    ∃ i : Cube k, x ∈ cell h i := by
  let q := fun a ↦ x a / h + ((k / 2 : ℕ) : ℝ)
  have hq (a : Fin 3) : 0 ≤ q a ∧ q a < ((k + 1 : ℕ) : ℝ) := by
    have he := (PiLp.norm_apply_le x a).trans hx
    rw [Real.norm_eq_abs, abs_le] at he
    unfold q
    push_cast
    constructor
    · have h₁ : -((k / 2 : ℕ) : ℝ) ≤ x a / h := (le_div_iff₀ hh).mpr (by linarith [he.1])
      linarith
    · have h₂ : x a / h ≤ ((k / 2 : ℕ) : ℝ) := (div_le_iff₀ hh).mpr he.2
      have hk : 2 * (↑(k / 2) : ℝ) ≤ k := by exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
      linarith
  let i : Cube k := fun a ↦ ⟨⌊q a⌋₊, (Nat.floor_lt (hq a).1).mpr (hq a).2⟩
  refine ⟨i, mem_cell.mpr fun a ↦ ?_⟩
  have h₁ : ((i a).val : ℝ) ≤ q a := Nat.floor_le (hq a).1
  have h₂ : q a < ((i a).val : ℝ) + 1 := Nat.lt_floor_add_one (q a)
  unfold q at h₁ h₂
  rw [grid_apply]
  constructor
  · rw [← le_div_iff₀' hh]
    linarith
  · have hu : x a / h < (i a).val - ((k / 2 : ℕ) : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hh] at hu
    linarith

theorem cell_distance (hh : 0 < h) (hi : x ∈ cell h i) : ‖grid h i - x‖ ≤ 2 * h := by
  have he : ‖grid h i - x‖ ^ 2 ≤ 3 * h ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _a : Fin 3, h ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [PiLp.sub_apply]
        have ha := mem_cell.mp hi a
        nlinarith
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith

/-- Piecewise constant interpolation with zero extension outside the cube. -/
def cellField (h : ℝ) (u : Cube k → ℝ) (x : R3) : ℝ :=
  ∑ i : Cube k, (cell h i).indicator (fun _ ↦ u i) x

theorem cellField_eq (hh : 0 < h) (u : Cube k → ℝ) (hi : x ∈ cell h i) :
    cellField h u x = u i := by
  rw [cellField, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hj
    exact Set.indicator_of_notMem (fun hj' ↦ hj (cell_unique hh hj' hi)) _
  · simp

def cellApprox (k : ℕ) (h : ℝ) (f : R3 → ℝ) : R3 → ℝ :=
  cellField (k := k) h (fun i ↦ f (grid h i))

theorem cellApprox_eq (hh : 0 < h) (f : R3 → ℝ) (hi : x ∈ cell h i) :
    cellApprox k h f x = f (grid h i) :=
  cellField_eq hh (fun j ↦ f (grid h j)) hi

theorem cellIndicator_integrable (h : ℝ) (i : Cube k) (c : ℝ) :
    Integrable ((cell h i).indicator (fun _ ↦ c)) volume :=
  (integrable_indicator_iff (measurableSet_cell _ _)).mpr
    (integrableOn_const (by rw [volume_cell]; finiteness))

theorem cellField_integrable (h : ℝ) (u : Cube k → ℝ) :
    Integrable (cellField h u) volume :=
  integrable_finsetSum _ fun i _ ↦ cellIndicator_integrable h i _

theorem cellApprox_integrable (k : ℕ) (h : ℝ) (f : R3 → ℝ) :
    Integrable (cellApprox k h f) volume :=
  cellField_integrable h (fun i : Cube k ↦ f (grid h i))

theorem integral_cellApprox (k : ℕ) (hh : 0 < h) (f : R3 → ℝ) :
    (∫ x, cellApprox k h f x) = ∑ i : Cube k, h ^ 3 * f (grid h i) := by
  unfold cellApprox cellField
  rw [integral_finsetSum _ (fun i _ ↦ cellIndicator_integrable h i _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_cell h i), measureReal_def,
    volume_cell, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, smul_eq_mul]

theorem cellApprox_support (k : ℕ) (hh : 0 < h) (hh1 : h ≤ 1) {f : R3 → ℝ}
    {R : ℝ} (hs : ∀ x, R ≤ ‖x‖ → f x = 0) (hx : R + 2 ≤ ‖x‖) :
    cellApprox k h f x = 0 := by
  unfold cellApprox cellField
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : x ∈ cell h i
  · rw [Set.indicator_of_mem hi]
    apply hs
    have he := norm_sub_norm_le x (grid h i)
    rw [norm_sub_rev] at he
    linarith [cell_distance hh hi]
  · exact Set.indicator_of_notMem hi _

end SeedCore.V5.B8Delta
