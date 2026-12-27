import SeedCore.V5.Green.B8DeltaPhysicalKernel
import SeedCore.V5.Green.B8DeltaLocalSlope

/-!
Physical discrepancy at a source-observer pair and its exact discrete
equation outside the source. These estimates use no assumptions about
how the grid wraps around an edge of the fundamental cube.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {L : ℝ}

def kernelDiscrepancy (L : ℝ) (p i : Cube k) :=
  scaledGreen (periodMesh L k) (displacement p i) -
    physicalKernel L (grid (periodMesh L k) i - grid (periodMesh L k) p)

theorem kernelDiscrepancy_unit (hL : 0 < L) (p i : Cube k) :
    kernelDiscrepancy L p i =
      (scaledGreen (periodMesh 1 k) (displacement p i) -
        periodicGreen 1 (grid (periodMesh 1 k) (displacement p i))) / L := by
  rw [kernelDiscrepancy, physicalKernel_displacement hL, physicalKernel_grid hL,
    scaledGreen_period_unit L, sub_div]

theorem lap_div_field (u : Cube k → ℝ) (L : ℝ) (i : Cube k) :
    lap (n := side k) (fun j ↦ u j / L) i = lap (n := side k) u i / L := by
  rw [lap_centered, lap_centered, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem lap_scaledGreen_unit {i : Cube k} (hi : i ≠ center k) :
    lap (n := side k) (scaledGreen (periodMesh 1 k)) i = -(periodMesh 1 k ^ 2) := by
  unfold scaledGreen pointGreen
  rw [lap_div_field, lap_chargeGreen, neutralPoint, siteCharge_eq, ite_eq_right hi, zero_sub]
  have hc : Fintype.card (SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.Sites (side k)) =
      (k + 1) ^ 3 := cube_card k
  rw [hc, periodMesh]
  push_cast
  field_simp

theorem lap_kernelDiscrepancy (hL : 0 < L) {p i : Cube k} (hi : i ≠ p) :
    lap (n := side k) (kernelDiscrepancy L p) i =
      -(pointDefect (periodMesh 1 k) (displacement p i)) / L := by
  let v := fun j : Cube k ↦ scaledGreen (periodMesh 1 k) j - periodicGreen 1 (grid (periodMesh 1 k) j)
  have he : kernelDiscrepancy L p = fun j ↦ v (center k - p + j) / L :=
    funext (kernelDiscrepancy_unit hL p)
  have hd : center k - p + i ≠ center k := by
    intro he'
    apply hi
    calc
      _ = p - center k + (center k - p + i) := by abel
      _ = _ := by rw [he', sub_add_cancel]
  rw [he, lap_div_field, lap_shift]
  unfold v
  rw [lap_sub_field, lap_scaledGreen_unit hd]
  unfold pointDefect gridLap displacement
  simp only [Function.comp_def]
  ring

theorem kernelDiscrepancy_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, 8 ≤ k + 1 →
      ∀ p i : Cube k, 1 ≤ ‖grid (periodMesh L k) (displacement p i)‖ →
        |kernelDiscrepancy L p i| ≤ B * periodMesh L k ∧
        |lap (n := side k) (kernelDiscrepancy L p) i| ≤ B * periodMesh L k ^ 4 := by
  obtain ⟨A, ha, hA⟩ := unit_point_rate
  obtain ⟨C, hc, hC⟩ := pointDefect_bound
  refine ⟨1 + A + C, by positivity, ?_⟩
  intro L hL k hk p i hi
  let d := displacement p i
  have hn : i ≠ p := by
    intro he
    rw [he, displacement, sub_add_cancel, grid_center, norm_zero] at hi
    norm_num at hi
  have hw := periodMesh_width 1 k
  have hh := periodMesh_pos one_pos k
  have hd : 1 ≤ L * siteRadius (periodMesh 1 k) d := by
    rw [← siteRadius_period_scale hL]
    exact hi.trans (le_add_of_nonneg_right (periodMesh_pos hL k).le)
  have h₁ : 1 / L ≤ siteRadius (periodMesh 1 k) d := (div_le_iff₀' hL).mpr hd
  rw [lap_kernelDiscrepancy hL hn, kernelDiscrepancy_unit hL, abs_div, abs_div, abs_neg,
    abs_of_pos hL, periodMesh_unit L k]
  constructor
  · refine (div_le_div_of_nonneg_right (hA k hk d) hL.le).trans ?_
    calc
      _ ≤ A * periodMesh 1 k / (1 / L) ^ 2 / L := by gcongr
      _ = A * (L * periodMesh 1 k) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · refine (div_le_div_of_nonneg_right (hC k _ hh hw (unit_mesh_small hk) d) hL.le).trans ?_
    calc
      _ ≤ C * periodMesh 1 k ^ 4 / (1 / L) ^ 5 / L := by gcongr
      _ = C * (L * periodMesh 1 k) ^ 4 := by field_simp
      _ ≤ _ := by gcongr; linarith

end SeedCore.V5.B8Delta
