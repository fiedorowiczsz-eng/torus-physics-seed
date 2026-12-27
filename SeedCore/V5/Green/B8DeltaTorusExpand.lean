import SeedCore.V5.Green.B8DeltaTorusThreshold
import SeedCore.V5.Green.B8DeltaTorusPoisson

/-!
Enlarging the period after taking the continuum limit gives the same
Coulomb kernel on compact sets as simultaneous expansion and refinement.
The representative here is extended by zero off the fundamental cube.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {S : Set R3} {p : ℝ≥0∞} {f : R3 → ℝ}

theorem torusGreen_outside (hL : 0 < L) {x : R3} (hx : x ∉ periodCell L) :
    torusGreen L x = 0 := by
  have he (k : ℕ) : torusGridKernel L k x = 0 := by
    unfold torusGridKernel periodField cellField
    refine Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hi ↦ hx ?_) _
    simpa only [sub_add_cancel] using (translated_cell_period
      (periodMesh_pos hL k) (periodMesh_width L k)).mpr ⟨i, hi⟩
  apply Filter.Tendsto.limUnder_eq
  simp only [he]
  exact tendsto_const_nhds

theorem torusGreen_indicator (hL : 0 < L) :
    (periodCell L).indicator (torusGreen L) = torusGreen L := by
  funext x
  by_cases hx : x ∈ periodCell L
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, torusGreen_outside hL hx]

theorem torusGreen_extension_memLp (hL : 0 < L) (hp : p ≠ 0) (hTop : p ≠ ∞)
    (hp' : p.toReal < 3) : MemLp (torusGreen L) p volume := by
  rw [← torusGreen_indicator hL,
    memLp_indicator_iff_restrict (measurableSet_periodCell L).nullMeasurableSet]
  exact memLp_torusGreen hL hp hTop hp'

theorem torusGreen_extension_integrable (hL : 0 < L) : Integrable (torusGreen L) volume :=
  memLp_one_iff_integrable.mp (torusGreen_extension_memLp hL one_ne_zero ENNReal.one_ne_top
    (by norm_num))

theorem torusGreen_extension_bound (hL : 0 < L) :
    ∀ᵐ y ∂volume, ‖torusGreen L y‖ ≤ torusMajorant y := by
  filter_upwards [(ae_restrict_iff' (measurableSet_periodCell L)).mp (torusGreen_domination hL)]
    with y hy
  by_cases he : y ∈ periodCell L
  · exact hy he
  rw [torusGreen_outside hL he, norm_zero]
  exact mul_nonneg (mul_nonneg greenConstant_pos.le (by positivity)) (green_nonneg y)

theorem torusGreen_local_power_limit (hS : IsCompact S) (hp : p ≠ 0) (hTop : p ≠ ∞)
    (hp' : p.toReal < 3) :
    Tendsto (fun L ↦ ∫ y in S, ‖torusGreen L y - green y‖ ^ p.toReal) atTop (𝓝 0) := by
  let F := fun (L : ℝ) y ↦ ‖torusGreen L y - green y‖ ^ p.toReal
  let g := fun y ↦ ‖torusMajorant y + green y‖ ^ p.toReal
  have hs := memLp_green_compact hS hp hTop hp'
  have hu : MemLp torusMajorant p (volume.restrict S) := hs.const_mul (greenConstant * (4 * π))
  have hi : IntegrableOn g S volume := (hu.add hs).integrable_norm_rpow hp hTop
  have hm : ∀ᶠ L : ℝ in atTop, AEStronglyMeasurable (F L) (volume.restrict S) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have h := (torusGreen_extension_integrable hL).aestronglyMeasurable.restrict (s := S)
    exact ((h.sub hs.aestronglyMeasurable).norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hb : ∀ᶠ L : ℝ in atTop, ∀ᵐ y ∂volume.restrict S, ‖F L y‖ ≤ g y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    filter_upwards [ae_restrict_of_ae (torusGreen_extension_bound hL)] with y hy
    unfold F g
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p.toReal)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ ENNReal.toReal_nonneg
    have hg : ‖green y‖ = green y := (Real.norm_eq_abs _).trans (abs_of_nonneg (green_nonneg _))
    exact (norm_sub_le _ _).trans ((add_le_add hy hg.le).trans (le_abs_self _))
  have ht := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun _ ↦ (0 : ℝ)) g hm hb hi (by
      filter_upwards [(volume.restrict S).ae_ne (0 : R3)] with y hy
      have he := ((torusGreen_expanding_limit (tendsto_id (x := (atTop : Filter ℝ)))
        tendsto_const_nhds hy).sub (tendsto_const_nhds (x := green y))).norm
      rw [sub_self, norm_zero] at he
      exact he.rpow_const_nhds_zero (ENNReal.toReal_pos hp hTop))
  rw [integral_zero] at ht
  exact ht

theorem torusGreen_local_tendsto_Lp {α : Type*} {l : Filter α} {d : α → ℝ}
    (hd : Tendsto d l atTop) (hd' : ∀ j, 0 < d j) (hS : IsCompact S)
    [Fact (1 ≤ p)] (hp : p ≠ 0) (hTop : p ≠ ∞) (hp' : p.toReal < 3) :
    Tendsto (fun j ↦ ((torusGreen_extension_memLp (hd' j) hp hTop hp').restrict S).toLp
      (torusGreen (d j))) l (𝓝 ((memLp_green_compact hS hp hTop hp').toLp green)) :=
  tendsto_toLp_of_integral_power hp hTop
    (fun j ↦ (torusGreen_extension_memLp (hd' j) hp hTop hp').restrict S)
    (memLp_green_compact hS hp hTop hp') ((torusGreen_local_power_limit hS hp hTop hp').comp hd)

theorem torusGreen_pair_limit (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun L ↦ ∫ y in periodCell L, torusGreen L y * f y) atTop (𝓝 (∫ y, green y * f y)) := by
  let F := fun (L : ℝ) y ↦ torusGreen L y * f y
  let g := fun y ↦ torusMajorant y * ‖f y‖
  have hi : Integrable g volume := by
    have he : Integrable (fun y ↦ green y * ‖f y‖) volume :=
      integrable_green_smul hf.norm hc.norm
    simpa only [g, torusMajorant, mul_assoc] using he.const_mul (greenConstant * (4 * π))
  have hm : ∀ᶠ L : ℝ in atTop, AEStronglyMeasurable (F L) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (torusGreen_extension_integrable hL).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hb : ∀ᶠ L : ℝ in atTop, ∀ᵐ y ∂volume, ‖F L y‖ ≤ g y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    filter_upwards [torusGreen_extension_bound hL] with y hy
    unfold F g
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have ht := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun y ↦ green y * f y) g hm hb hi (by
      filter_upwards [volume.ae_ne (0 : R3)] with y hy
      exact (torusGreen_expanding_limit tendsto_id tendsto_const_nhds hy).mul tendsto_const_nhds)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := periodCell L)
    (fun y hy ↦ by unfold F; rw [torusGreen_outside hL hy, zero_mul])).symm

/-- Continuum limit first, followed by expansion of the period. -/
theorem torusPotential_tendsto_newton (hf : Continuous f) (hc : HasCompactSupport f) (x : R3) :
    Tendsto (fun L ↦ torusPotential L f x) atTop (𝓝 (newton f x)) := by
  rw [newton_translate]
  refine (torusGreen_pair_limit (f := fun y ↦ f (y + x)) (by fun_prop)
    (hc.comp_homeomorph (Homeomorph.addRight x))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (torusPotential_formula hL hf x).symm

end SeedCore.V5.B8Delta
