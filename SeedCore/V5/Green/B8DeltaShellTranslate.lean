import SeedCore.V5.Green.B8DeltaPhysicalKernel
import SeedCore.V5.Green.B8DeltaShellProfile
import SeedCore.V5.Green.B8DeltaUniformRate

/-!
Translate the compact test even when the observation point lies on a
seam. Inside one period the product of the shifted physical kernel and
the shell equals a compact smooth section, uniformly in the period.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter

namespace SeedCore.V5.B8Delta

variable {L R : ℝ} {x : R3} {f g : R3 → ℝ}

theorem torusPotential_compact_translate (hL : 0 < L) (hr : R < L / 2)
    (hs : ∀ y, R ≤ ‖y‖ → f y = 0) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ y, g y = physicalKernel L (y - x) * f y) :
    torusPotential L (f ∘ wrap L) x = ∫ y, g y := by
  have hz (y : R3) (hy : R ≤ ‖y‖) : g y = 0 := by rw [he, hs y hy, mul_zero]
  have hc : Continuous (f ∘ wrap L) :=
    (periodize_contDiff (n := 0) hL hr (support_coords hs) (contDiff_zero.mpr hf)).continuous
  have hd : Continuous (g ∘ wrap L) :=
    (periodize_contDiff (n := 0) hL hr (support_coords hz) (contDiff_zero.mpr hg)).continuous
  have ht := periodMean_translate hL (cubePeriodic_comp_wrap hL g) hd x
  rw [periodMean, periodMean, div_left_inj₀ (by positivity : L ^ 3 ≠ 0)] at ht
  rw [torusPotential_formula hL hc, ← integral_periodCell hr hz]
  calc
    _ = ∫ y in periodCell L, (g ∘ wrap L) (y + x) := by
      refine integral_congr_ae ?_
      filter_upwards [physicalKernel_ae hL] with y hy
      have hu := ((physicalKernel_periodic hL).translate (-x)).wrap_eq (y + x)
      simp only [← sub_eq_add_neg, add_sub_cancel_right] at hu
      rw [Function.comp_apply, Function.comp_apply, he, hu, hy]
    _ = ∫ y in periodCell L, (g ∘ wrap L) y := ht
    _ = _ := by
      refine setIntegral_congr_fun (measurableSet_periodCell _) fun y hy ↦ ?_
      apply periodize_eq hL hr (support_coords hz)
      intro a
      have ha := mem_periodCell.mp hy a
      exact abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩

theorem unit_shell_zero (y : R3) (hy : 3 ≤ ‖y‖) : shellSource 1 y = 0 :=
  shellSource_outer one_pos (by linarith)

theorem shellSection_eq (hL : 256 ≤ L) (hx : ‖x‖ = 256) (hx' : ∀ a, |x a| ≤ L / 2) (y : R3) :
    shellSection L⁻¹ x y = physicalKernel L (y - x) * shellSource 1 y := by
  by_cases hy : 3 ≤ ‖y‖
  · rw [shellSection_zero _ _ y hy, unit_shell_zero y hy, mul_zero]
  have hp : 0 < L := by linarith
  have h₁ : ∀ a, |(y - x) a| < 3 * L / 4 := by
    intro a
    have hu := PiLp.norm_apply_le y a
    rw [Real.norm_eq_abs] at hu
    rw [PiLp.sub_apply]
    exact (abs_sub _ _).trans_lt (by linarith [hx' a])
  have h₂ : 2 * 1 < ‖y - x‖ := by
    have hu := norm_sub_norm_le x y
    rw [norm_sub_rev] at hu
    linarith
  rw [physicalKernel_formula hp h₁, ← (outerKernel_green one_pos h₂).eq_of_nhds]
  rfl

theorem torusPotential_unit_shell (hL : 256 ≤ L) (hx : ‖x‖ = 256) (hx' : ∀ a, |x a| ≤ L / 2) :
    torusPotential L (shellSource 1 ∘ wrap L) x = ∫ y, shellSection L⁻¹ x y :=
  torusPotential_compact_translate (by linarith) (by linarith : 3 < L / 2) unit_shell_zero
    (shellSource_four one_pos).continuous (shellSection_contDiff _ _).continuous
    (shellSection_eq hL hx hx')

end SeedCore.V5.B8Delta
