import SeedCore.V5.Green.B8DeltaShellTranslate
import SeedCore.V5.Green.B8DeltaPhysicalError
import SeedCore.V5.Green.B8DeltaProbeLift

/-!
For any displacement of length 256 the discrepancy between the sampled
kernel and its continuum model is second order in the mesh. This fixed
length is just a choice of units. All orientation and period dependence
has already been included in uniform bounds.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ}

theorem large_period_fits (hL : 256 ≤ L) (hs : periodMesh L k ≤ 1) :
    8 ≤ k + 1 ∧ 5 ≤ (↑(k / 2) : ℝ) * periodMesh L k := by
  have hh := periodMesh_pos (by linarith : 0 < L) k
  have hw := periodMesh_width L k
  have hc : (k : ℝ) + 1 ≤ 2 * (↑(k / 2) : ℝ) + 2 :=
    by exact_mod_cast (show k + 1 ≤ 2 * (k / 2) + 2 by omega)
  constructor
  · have he : (8 : ℝ) ≤ k + 1 := by
      linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (k : ℝ) + 1) hs]
    exact_mod_cast he
  · linarith [mul_le_mul_of_nonneg_right hc hh.le]

theorem shellPair_discrepancy (hL : 256 ≤ L) {p : Cube k} (hp : ‖grid (periodMesh L k) p‖ = 256) :
    shellPair (periodMesh L k) (kernelDiscrepancy L p) =
      meshNewton k (periodMesh L k) (shellSource 1) p -
        (∑ i : Cube k, shellSection L⁻¹ (grid (periodMesh L k) p) (grid (periodMesh L k) i)) *
          periodMesh L k ^ 3 := by
  have hh := periodMesh_pos (by linarith : 0 < L) k
  have hx := grid_in_closed_period hh (periodMesh_width L k) p
  rw [meshNewton_displacement_eq hh, ← sub_mul, ← Finset.sum_sub_distrib, shellPair]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [kernelDiscrepancy, sub_mul, shellSection_eq hL hp hx]

theorem shellPair_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 256 ≤ L → ∀ k : ℕ, periodMesh L k ≤ 1 →
      ∀ p : Cube k, ‖grid (periodMesh L k) p‖ = 256 →
        |shellPair (periodMesh L k) (kernelDiscrepancy L p)| ≤ C * periodMesh L k ^ 2 := by
  obtain ⟨B, hb, hB⟩ := meshNewton_uniform_period_bound (by norm_num : (1 : ℝ) ≤ 3)
    unit_shell_zero (shellSource_four one_pos) (shellSource_compact one_pos)
  obtain ⟨M, hm, hM⟩ := shellSection_derivative_bound
  refine ⟨B + (2 * (3 + 2) + 3) ^ 3 * (2 * M), by positivity, ?_⟩
  intro L hL k hs p hp
  have hh := periodMesh_pos (by linarith : 0 < L) k
  have hx := grid_in_closed_period hh (periodMesh_width L k) p
  have he := hB L (by linarith) k hs p
  rw [torusPotential_unit_shell hL hp hx] at he
  have hu : |L⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < L))]
    exact inv_le_one_of_one_le₀ (by linarith)
  have ht := compact_quadrature hh hs (by norm_num : (0 : ℝ) ≤ 3)
    (by linarith [(large_period_fits hL hs).2] :
      3 + 2 * periodMesh L k ≤ (↑(k / 2) : ℝ) * periodMesh L k)
    (shellSection_zero L⁻¹ (grid (periodMesh L k) p)) (shellSection_contDiff _ _)
    (shellSection_compact _ _) (hM _ hu _ hp.le)
  rw [shellPair_discrepancy hL hp, add_mul, abs_sub_comm]
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans (add_le_add ht he |>.trans_eq (add_comm _ _))

theorem kernelDiscrepancy_anchor :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, periodMesh L k ≤ 1 / 32 →
      ∀ p : Cube k, ‖grid (periodMesh L k) p‖ = 256 →
        |kernelDiscrepancy L p (center k)| ≤ C * periodMesh L k ^ 2 := by
  obtain ⟨B, hb, hB⟩ := kernelDiscrepancy_bound
  obtain ⟨D, hd, hD⟩ := shellPair_rate
  obtain ⟨C, hc, hC⟩ := point_from_shell hb hd
  refine ⟨C, hc, ?_⟩
  intro L hL k hs p hp
  have hr : 256 ≤ L := hp.ge.trans (grid_period_norm hL p)
  have hh := periodMesh_pos hL k
  have hs' : periodMesh L k ≤ 1 := by linarith
  obtain ⟨hk, hw⟩ := large_period_fits hr hs'
  refine hC k _ hh hs hw _ ?_ (hD L hr k hs' p hp)
  intro i hi
  exact hB L hL k hk p i (by linarith [grid_displacement_control hh p i])

end SeedCore.V5.B8Delta
