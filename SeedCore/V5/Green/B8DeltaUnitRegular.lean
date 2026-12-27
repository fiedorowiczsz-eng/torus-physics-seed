import SeedCore.V5.Green.B8DeltaTorusVolume
import SeedCore.V5.Green.B8DeltaFreeStencil

/-!
A single compact regular part suffices on a neighborhood of the entire
closed unit cube. In this chart, including the origin, the regular part
has constant Laplacian. This identity removes the uniform background
from the pointwise consistency error.
-/

set_option autoImplicit false

noncomputable section

open Filter Real InnerProductSpace Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {x : R3} {h : ℝ} {k : ℕ}

def unitRegular : R3 → ℝ := cutoff 3 * (poleRemainder 1 - outerKernel (1 / 8))

theorem unitRegular_compact : HasCompactSupport unitRegular :=
  (cutoff_compact (by norm_num : (0 : ℝ) < 3)).mul_right

theorem unitRegular_contDiff : ContDiff ℝ 4 unitRegular :=
  (cutoff_smooth _).mul ((poleRemainder_four one_pos).sub (outerKernel_contDiff (by norm_num)))

theorem unitRegular_eq (hx : ‖x‖ < 3) :
    unitRegular =ᶠ[𝓝 x] poleRemainder 1 - outerKernel (1 / 8) := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [unitRegular, Pi.mul_apply, cutoff_one (by norm_num) (le_of_lt hy), one_mul]

theorem unitRegular_laplacian (hx : ∀ a, |x a| < 3 / 4) : Δ unitRegular x = 1 := by
  obtain ⟨b, hb⟩ := exists_large_coord x
  have hn : ‖x‖ < 3 := by linarith [hx b]
  have he : periodShell 1 x = shellSource (1 / 8) x := by
    exact periodize_eq one_pos (by norm_num : (1 : ℝ) / 4 < 1 / 2)
      (fun _ hy ↦ shellSource_support one_pos hy) (fun a ↦ by linarith [hx a])
  have hd : ContDiff ℝ 2 (outerKernel (1 / 8)) :=
    (outerKernel_contDiff (by norm_num)).of_le (by norm_num)
  rw [(laplacian_congr_nhds (unitRegular_eq hn)).eq_of_nhds,
    (poleRemainder_contDiff one_pos).contDiffAt.laplacian_sub hd.contDiffAt,
    poleRemainder_laplacian one_pos, he, shellSource]
  ring

theorem periodicGreen_unit_eq (hx : ∀ a, |x a| < 3 / 4) :
    periodicGreen 1 x = green x + unitRegular x := by
  obtain ⟨b, hb⟩ := exists_large_coord x
  have hn : ‖x‖ < 3 := by linarith [hx b]
  have hs (y : R3) (hy : localPole (1 / 8) y ≠ 0) (a : Fin 3) : |y a| ≤ 1 / 4 := by
    have hu := PiLp.norm_apply_le y a
    rw [Real.norm_eq_abs] at hu
    exact hu.trans (le_of_not_gt fun h ↦ hy (localPole_outer (by norm_num) (by linarith)))
  have he : localPole (1 / 8) (wrap 1 x) = localPole (1 / 8) x :=
    periodize_eq one_pos (by norm_num : (1 : ℝ) / 4 < 1 / 2) hs (fun a ↦ by linarith [hx a])
  rw [periodicGreen, Pi.add_apply, Function.comp_apply, he, localPole, Pi.sub_apply,
    (unitRegular_eq hn).eq_of_nhds, Pi.sub_apply]
  ring

theorem unit_grid_norm (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1) (i : Cube k) :
    ‖grid h i‖ ≤ 1 := by
  obtain ⟨a, ha⟩ := exists_large_coord (grid h i)
  exact ha.trans ((grid_coord_half_period hh i a).trans_eq hw)

theorem unit_grid_near (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1) (hs : h ≤ 1 / 8)
    {i : Cube k} (hx : ‖x - grid h i‖ ≤ h) :
    ∀ a, |x a| < 3 / 4 := by
  intro a
  have he := (PiLp.norm_apply_le (x - grid h i) a).trans hx
  rw [Real.norm_eq_abs, PiLp.sub_apply] at he
  have hb := grid_in_closed_period hh hw i a
  have hu := abs_sub_le (x a) (grid h i a) 0
  rw [sub_zero, sub_zero] at hu
  linarith

theorem periodicGreen_unit_stencil (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1)
    (hs : h ≤ 1 / 8) (i : Cube k) :
    gridLap h (periodicGreen 1) i = freeStencil h green (grid h i) +
      freeStencil h unitRegular (grid h i) := by
  have he : freeStencil h (periodicGreen 1) (grid h i) =
      freeStencil h (green + unitRegular) (grid h i) :=
    freeStencil_congr hh fun _ hy ↦ periodicGreen_unit_eq (unit_grid_near hh hw hs hy)
  rw [periodic_stencil (periodicGreen_periodic one_pos) hw]
  change freeStencil h (periodicGreen 1) (grid h i) = _
  rw [he, freeStencil, freeStencil, freeStencil, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

end SeedCore.V5.B8Delta
