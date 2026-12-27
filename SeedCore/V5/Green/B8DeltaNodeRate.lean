import SeedCore.V5.Green.B8DeltaShellError
import SeedCore.V5.Green.B8DeltaNodeScale

/-!
Second-order convergence at the actual grid nodes, with explicit powers
of the mesh, distance to the source, and physical side length. Dilation
removes the auxiliary choice of units from the shell estimate.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h L : ℝ}

theorem scaledGreen_anchor :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 / 32 →
      ∀ p : Cube k, ‖grid h p‖ = 256 →
        |pointGreen k p - nodeModel k p| ≤ B * h ^ 3 := by
  obtain ⟨B, hb, hB⟩ := kernelDiscrepancy_anchor
  refine ⟨B, hb, ?_⟩
  intro k h hh hs p hp
  let L := ((k : ℝ) + 1) * h
  let q := displacement p (center k)
  have he : displacement q (center k) = p := by unfold q displacement; abel
  have hw : periodMesh L k = h := periodMesh_full _ _
  have hu := hB L (by unfold L; positivity) k (by rwa [hw]) q
    (by rw [hw, show q = displacement p (center k) from rfl, grid_reverse_norm]; exact hp)
  rw [kernelDiscrepancy, physicalKernel_displacement (by unfold L; positivity),
    he, hw, scaled_discrepancy_node hh, div_le_iff₀ hh] at hu
  exact hu.trans_eq (by ring)

theorem pointGreen_node_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ p : Cube k,
      |pointGreen k p - nodeModel k p| ≤ C / (‖grid 1 p‖ + 1) ^ 3 := by
  obtain ⟨A, ha, hA⟩ := scaledGreen_anchor
  obtain ⟨B, hb, hB⟩ := nodeModel_bound
  refine ⟨max (A * 257 ^ 3) ((6 + B) * 8193 ^ 3), by positivity, ?_⟩
  intro k p
  rw [le_div_iff₀ (by positivity)]
  by_cases hp : 8192 ≤ ‖grid 1 p‖
  · have hn : 0 < ‖grid 1 p‖ := by linarith
    let h := 256 / ‖grid 1 p‖
    have hh : 0 < h := by unfold h; positivity
    have hs : h ≤ 1 / 32 := (div_le_iff₀ hn).mpr (by linarith)
    have he : h * ‖grid 1 p‖ = 256 := div_mul_cancel₀ _ hn.ne'
    have ht := hA k h hh hs p (by rw [norm_grid_rescale, abs_of_pos hh, he])
    refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (‖grid 1 p‖ + 1) ^ 3)).trans
      (le_trans ?_ (le_max_left _ _))
    rw [mul_assoc, ← mul_pow]
    have hu : h * (‖grid 1 p‖ + 1) ≤ 257 := by rw [mul_add, he]; linarith
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have hu := (abs_sub _ _).trans (add_le_add (pointGreen_bound k p) (hB k p))
    have ht : ‖grid 1 p‖ + 1 ≤ 8193 := by linarith
    exact mul_le_mul hu (pow_le_pow_left₀ (by positivity) ht 3) (by positivity) (by positivity)

theorem scaledGreen_node_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ p : Cube k,
      |scaledGreen h p - physicalKernel (((k : ℝ) + 1) * h) (grid h p)| ≤
        C * h ^ 2 / siteRadius h p ^ 3 := by
  obtain ⟨C, hc, hC⟩ := pointGreen_node_rate
  refine ⟨C, hc, ?_⟩
  intro k h hh p
  have hd : siteRadius h p = h * (‖grid 1 p‖ + 1) := by
    rw [siteRadius, norm_grid_rescale, abs_of_pos hh, mul_add, mul_one]
  rw [scaled_discrepancy_node hh, hd]
  refine (div_le_div_of_nonneg_right (hC k p) hh.le).trans_eq ?_
  field_simp

theorem scaledGreen_torus_node_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, ∀ p : Cube k,
      grid (periodMesh L k) p ∈ periodInterior L → grid (periodMesh L k) p ≠ 0 →
      |scaledGreen (periodMesh L k) p - torusGreen L (grid (periodMesh L k) p)| ≤
        C * periodMesh L k ^ 2 / siteRadius (periodMesh L k) p ^ 3 := by
  obtain ⟨C, hc, hC⟩ := scaledGreen_node_rate
  refine ⟨C, hc, ?_⟩
  intro L hL k p hx hn
  have he := hC k _ (periodMesh_pos hL k) p
  rwa [periodMesh_width, physicalKernel_eq hL hx hn] at he

end SeedCore.V5.B8Delta
