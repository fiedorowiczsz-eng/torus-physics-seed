import SeedCore.V5.Green.B8DeltaPointScale

/-!
Use a single periodic lift in physical coordinates. It agrees with the
volume representative almost everywhere, and samples at arbitrary
cyclic displacements are computed without selecting a seam convention.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {L : ℝ} {x : R3}

def physicalKernel (L : ℝ) (x : R3) := periodicGreen 1 (L⁻¹ • x) / L

theorem physicalKernel_periodic (hL : 0 < L) : cubePeriodic L (physicalKernel L) := by
  intro a y
  rw [physicalKernel, physicalKernel, smul_add, inv_smul_smul₀ hL.ne']
  have he := periodicGreen_periodic one_pos a (L⁻¹ • y)
  rw [one_smul] at he
  rw [he]

theorem physicalKernel_eq (hL : 0 < L) (hx : x ∈ periodInterior L) (hn : x ≠ 0) :
    physicalKernel L x = torusGreen L x := by
  have hi := periodInterior_unit hL hx
  have hn' := smul_ne_zero (inv_ne_zero hL.ne') hn
  have he := torusGreen_dilation one_pos hL hi hn'
  rw [mul_one, smul_inv_smul₀ hL.ne'] at he
  rw [physicalKernel, periodicGreen_eq one_pos hi hn', he]

theorem physicalKernel_ae (hL : 0 < L) :
    physicalKernel L =ᵐ[volume.restrict (periodCell L)] torusGreen L := by
  filter_upwards [periodCell_ae_interior L, (volume.restrict (periodCell L)).ae_ne (0 : R3)]
    with y hy hn
  exact physicalKernel_eq hL hy hn

theorem physicalKernel_formula (hL : 0 < L) (hx : ∀ a, |x a| < 3 * L / 4) :
    physicalKernel L x = green x + L⁻¹ * unitRegular (L⁻¹ • x) := by
  have hi : ∀ a, |(L⁻¹ • x) a| < 3 / 4 := by
    intro a
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL]
    linarith [hx a]
  rw [physicalKernel, periodicGreen_unit_eq hi, green_dilation (inv_pos.mpr hL),
    div_inv_eq_mul, add_div, mul_div_cancel_right₀ _ hL.ne', inv_mul_eq_div]

theorem grid_period_normalize (hL : 0 < L) (p : Cube k) :
    L⁻¹ • grid (periodMesh L k) p = grid (periodMesh 1 k) p := by
  rw [grid_period_unit, inv_smul_smul₀ hL.ne']

theorem physicalKernel_grid (hL : 0 < L) (p : Cube k) :
    physicalKernel L (grid (periodMesh L k) p) =
      periodicGreen 1 (grid (periodMesh 1 k) p) / L := by
  rw [physicalKernel, grid_period_normalize hL]

theorem physicalKernel_displacement (hL : 0 < L) (p i : Cube k) :
    physicalKernel L (grid (periodMesh L k) i - grid (periodMesh L k) p) =
      physicalKernel L (grid (periodMesh L k) (displacement p i)) := by
  have he := ((physicalKernel_periodic hL).translate (-grid (periodMesh L k) p)).grid_shift
    (periodMesh_width L k) p (displacement p i)
  have hd : p - center k + displacement p i = i := by unfold displacement; abel
  simpa only [hd, ← sub_eq_add_neg, add_sub_cancel_right] using he

theorem siteRadius_period_scale (hL : 0 < L) (i : Cube k) :
    siteRadius (periodMesh L k) i = L * siteRadius (periodMesh 1 k) i := by
  rw [siteRadius, siteRadius, grid_period_unit L, norm_smul, Real.norm_eq_abs, abs_of_pos hL,
    periodMesh_unit L, mul_add]

theorem grid_period_norm (hL : 0 < L) (i : Cube k) : ‖grid (periodMesh L k) i‖ ≤ L := by
  obtain ⟨a, ha⟩ := exists_large_coord (grid (periodMesh L k) i)
  exact ha.trans ((grid_coord_half_period (periodMesh_pos hL k) i a).trans_eq (periodMesh_width L k))

end SeedCore.V5.B8Delta
