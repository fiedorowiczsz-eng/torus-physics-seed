import SeedCore.V5.Green.B8DeltaLocalEnergy
import SeedCore.V5.Green.B8DeltaCompactQuadrature

/-!
Mass bounds for the singular local probe and its smooth shell. The
first bound uses the volume of the actual half-open cells. The second
uses symmetric quadrature and the exact continuum shell integral.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ} {y : R3}

theorem localPole_abs_le (x : R3) : |localPole 1 x| ≤ green x := by
  have he : localPole 1 x = cutoff 1 x * green x := by
    rw [localPole, Pi.sub_apply, outerKernel]
    ring
  rw [he, abs_of_nonneg (mul_nonneg (show 0 ≤ cutoff 1 x from unitCut.nonneg) (green_nonneg x))]
  exact mul_le_of_le_one_left (green_nonneg _) unitCut.le_one

theorem localPole_cell_le (hh : 0 < h) (hs : h ≤ 1) (i : Cube k) (hy : y ∈ cell h i)
    (hn : y ≠ 0) : |localPole 1 (grid h i)| ≤ 3 * |localPole 5 y| := by
  by_cases hi : 2 * 1 < ‖grid h i‖
  · rw [localPole_outer one_pos hi, abs_zero]
    positivity
  have hd := cell_distance hh hy
  have he := norm_sub_norm_le y (grid h i)
  rw [norm_sub_rev] at he
  rw [localPole_inner (by norm_num : (0 : ℝ) < 5) (by linarith : ‖y‖ < 5), abs_of_nonneg (green_nonneg y)]
  refine (localPole_abs_le _).trans ?_
  by_cases ho : grid h i = 0
  · rw [ho, show green 0 = 0 by simp [green]]
    exact mul_nonneg (by norm_num) (green_nonneg _)
  have hu : ‖y‖ ≤ 3 * ‖grid h i‖ := by linarith [(integralGrid_grid h i).norm_lower hh ho]
  have hp := norm_pos_iff.mpr hn
  have hq := norm_pos_iff.mpr ho
  rw [green, green, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]

theorem localPole_grid_mass :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∑ i : Cube k, |localPole 1 (grid h i)|) * h ^ 3 ≤ B := by
  let f := fun y : R3 ↦ |localPole 1 y|
  let g := fun y : R3 ↦ 3 * |localPole 5 y|
  have hg (y : R3) : 0 ≤ g y := by unfold g; positivity
  refine ⟨∫ y, g y, integral_nonneg hg, ?_⟩
  intro k h hh hs
  rw [mul_comm, Finset.mul_sum]
  change (∑ i : Cube k, h ^ 3 * f (grid h i)) ≤ _
  rw [← integral_cellApprox k hh]
  refine integral_mono_ae (cellApprox_integrable k h f)
    ((localPole_integrable (by norm_num : (0 : ℝ) < 5)).abs.const_mul 3) ?_
  filter_upwards [volume.ae_ne (0 : R3)] with y hn
  by_cases hy : ∃ i : Cube k, y ∈ cell h i
  · obtain ⟨i, hi⟩ := hy
    rw [cellApprox_eq hh f hi]
    exact localPole_cell_le hh hs i hi hn
  · have hz : cellApprox k h f y = 0 := by
      unfold cellApprox cellField
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hi ↦ hy ⟨i, hi⟩) _
    rw [hz]
    exact hg y

theorem shellSource_grid_mass :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      5 ≤ (↑(k / 2) : ℝ) * h →
        |(∑ i : Cube k, shellSource 1 (grid h i)) * h ^ 3 + 1| ≤ B * h ^ 2 := by
  obtain ⟨M, _, hm, _, hM, _⟩ := compact_derivative_bounds (shellSource_four one_pos)
    (shellSource_compact one_pos)
  refine ⟨(2 * (3 + 2) + 3) ^ 3 * (2 * M), by positivity, ?_⟩
  intro k h hh hs hk
  have he := compact_quadrature hh hs (by norm_num : (0 : ℝ) ≤ 3)
    (by linarith : 3 + 2 * h ≤ (↑(k / 2) : ℝ) * h)
    (fun _ hx ↦ shellSource_outer one_pos (by linarith)) (shellSource_four one_pos)
    (shellSource_compact one_pos) hM
  rwa [integral_shellSource one_pos, sub_neg_eq_add] at he

end SeedCore.V5.B8Delta
