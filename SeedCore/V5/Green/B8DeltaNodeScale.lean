import SeedCore.V5.Green.B8DeltaPhysicalKernel

/-!
Normalize the physical kernel in units of one lattice spacing. In
particular, its samples on finite tori are uniformly bounded, including
the chosen representative at the pole.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h L : ℝ} {x : R3}

theorem grid_reverse_norm (h : ℝ) (i : Cube k) :
    ‖grid h (displacement i (center k))‖ = ‖grid h i‖ := by
  rw [norm_grid_rescale, norm_grid_rescale h i]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← sq_abs, grid_origin_reflection (displacement i (center k)) i
    (by unfold displacement; abel), sq_abs]

theorem periodMesh_full (h : ℝ) (k : ℕ) : periodMesh (((k : ℝ) + 1) * h) k = h :=
  mul_div_cancel_left₀ _ (by positivity)

theorem physicalKernel_model_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 0 < L → ∀ x : R3, (∀ a, |x a| ≤ L / 2) →
      |physicalKernel L x - green x| ≤ B / L := by
  obtain ⟨B, hb⟩ := unitRegular_compact.exists_bound_of_continuous unitRegular_contDiff.continuous
  refine ⟨B, (norm_nonneg _).trans (hb 0), ?_⟩
  intro L hL x hx
  rw [physicalKernel_formula hL (fun a ↦ by linarith [hx a]), add_sub_cancel_left,
    inv_mul_eq_div, abs_div, abs_of_pos hL, ← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (hb _) hL.le

def nodeModel (k : ℕ) (p : Cube k) := periodicGreen 1 (grid (periodMesh 1 k) p) / ((k : ℝ) + 1)

theorem physicalKernel_node (hh : 0 < h) (p : Cube k) :
    physicalKernel (((k : ℝ) + 1) * h) (grid h p) = nodeModel k p / h := by
  have he := physicalKernel_grid (by positivity : 0 < ((k : ℝ) + 1) * h) p
  rw [periodMesh_full] at he
  rw [he, nodeModel, div_div]

theorem nodeModel_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ p : Cube k, |nodeModel k p| ≤ B := by
  obtain ⟨B, hb, hB⟩ := physicalKernel_model_bound
  refine ⟨B + 1 / (4 * π), by positivity, ?_⟩
  intro k p
  have he := hB ((k : ℝ) + 1) (by positivity) (grid 1 p)
    (grid_in_closed_period one_pos (mul_one _) p)
  have hu := physicalKernel_node one_pos p
  rw [mul_one, div_one] at hu
  rw [hu] at he
  have ht := (integralGrid_grid 1 p).green_bound one_pos
  rw [mul_one] at ht
  have hv := abs_sub_le (nodeModel k p) (green (grid 1 p)) 0
  rw [sub_zero, sub_zero] at hv
  exact hv.trans (add_le_add (he.trans (div_le_self hb (by simp))) ht)

theorem scaled_discrepancy_node (hh : 0 < h) (p : Cube k) :
    |scaledGreen h p - physicalKernel (((k : ℝ) + 1) * h) (grid h p)| =
      |pointGreen k p - nodeModel k p| / h := by
  rw [physicalKernel_node hh, scaledGreen, ← sub_div, abs_div, abs_of_pos hh]

end SeedCore.V5.B8Delta
