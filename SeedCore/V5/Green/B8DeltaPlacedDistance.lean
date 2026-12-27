import SeedCore.V5.Green.B8DeltaPlacedScale
import SeedCore.V5.Green.B8DeltaPlacedIntegral

/-!
The integral formula in physical units agrees with the actual L²
distance on the translated fundamental cube. Both comparison terms
and their difference are square integrable there.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ}

theorem placedError_memLp (d : Fin 2) (hk : 8 ≤ width k) (hh : 0 < h) :
    MemLp (placedError d k h) 2 volume := by
  obtain ⟨_, _, hD⟩ := placedDistance_unit_squared_rate
  have he : placedError d k h = fun x ↦ placedError d k 1 (h⁻¹ • x) / h := by
    funext x
    have hu := placedError_dilation hh d k (h⁻¹ • x)
    rw [smul_inv_smul₀ hh.ne'] at hu
    exact hu
  have hm : Measurable (placedError d k h) := by
    rw [he]
    exact ((placedError_measurable d hk).comp
      (show Measurable (fun x : R3 ↦ h⁻¹ • x) by fun_prop)).div_const h
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable,
    ← integrable_comp_smul_iff volume _ hh.ne']
  simp only [placedError_dilation hh, norm_div, div_pow]
  exact (hD d k hk).1.div_const _

theorem placedKernel_memLp (d : Fin 2) (k : ℕ) (h : ℝ) :
    MemLp (placedKernel d k h) 2 (volume.restrict (placedDomain d k h)) := by
  have he : MemLp (cellPotential k h) 2 volume := memLp_cellField h _ _
  exact (he.comp_measurePreserving (measurePreserving_add_right volume (h • sampleShift d))).restrict _

theorem physicalKernel_placed_memLp (d : Fin 2) (hk : 8 ≤ width k) (hh : 0 < h) :
    MemLp (physicalKernel (width k * h)) 2 (volume.restrict (placedDomain d k h)) := by
  have he := placedError_memLp d hk hh
  rw [placedError, memLp_indicator_iff_restrict (measurableSet_placedDomain d k h).nullMeasurableSet]
    at he
  simpa only [sub_sub_cancel] using (placedKernel_memLp d k h).sub he

theorem placedDistance_eq_dist (d : Fin 2) (hk : 8 ≤ width k) (hh : 0 < h) :
    placedDistance d k h =
      dist ((placedKernel_memLp d k h).toLp (placedKernel d k h))
        ((physicalKernel_placed_memLp d hk hh).toLp (physicalKernel (width k * h))) := by
  have he := (placedKernel_memLp d k h).sub (physicalKernel_placed_memLp d hk hh)
  rw [dist_eq_norm]
  change placedDistance d k h = ‖he.toLp _‖
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top he.aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, placedDistance]
  simp only [Real.rpow_two]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := placedDomain d k h)
    (f := fun x ↦ ‖placedError d k h x‖ ^ 2) (by
      intro y hy
      rw [placedError, Set.indicator_of_notMem hy, norm_zero, zero_pow (by decide : 2 ≠ 0)])]
  apply setIntegral_congr_fun (measurableSet_placedDomain d k h)
  intro x hx
  dsimp only
  rw [placedError, Set.indicator_of_mem hx]

end SeedCore.V5.B8Delta
