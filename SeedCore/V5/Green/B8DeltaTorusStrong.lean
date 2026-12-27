import SeedCore.V5.Green.B8DeltaTorusKernel
import SeedCore.V5.Green.B8DeltaLp

/-!
Strong convergence at fixed physical period, including the cell of the
point charge. The dominating function is a constant multiple of the
free-space Coulomb kernel on the same fundamental cube.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {p : ℝ≥0∞}

/-- An envelope independent of the period and of the refinement level. -/
def torusMajorant (x : R3) := greenConstant * (4 * π) * green x

theorem memLp_torusMajorant (L : ℝ) (hp : p ≠ 0) (hTop : p ≠ ∞) (hp' : p.toReal < 3) :
    MemLp torusMajorant p (volume.restrict (periodCell L)) :=
  ((memLp_green_compact (isCompact_closedBall (0 : R3) L) hp hTop hp').const_mul
    (greenConstant * (4 * π))).mono_measure
      (Measure.restrict_mono (periodCell_subset_closedBall L) le_rfl)

theorem torusGridKernel_domination (hL : 0 < L) (k : ℕ) :
    ∀ᵐ y ∂volume.restrict (periodCell L), ‖torusGridKernel L k y‖ ≤ torusMajorant y := by
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L),
    (volume.restrict (periodCell L)).ae_ne (0 : R3)] with y hy hn
  rw [Real.norm_eq_abs]
  exact (torusGridKernel_bound hL k hy hn).trans_eq (by unfold torusMajorant green; field_simp)

theorem torusGreen_domination (hL : 0 < L) :
    ∀ᵐ y ∂volume.restrict (periodCell L), ‖torusGreen L y‖ ≤ torusMajorant y := by
  filter_upwards [torusGridKernel_tendsto_ae hL, ae_all_iff.mpr (torusGridKernel_domination hL)]
    with y hy hb
  exact le_of_tendsto' hy.norm hb

theorem torusGreen_measurable (hL : 0 < L) :
    AEStronglyMeasurable (torusGreen L) (volume.restrict (periodCell L)) :=
  aestronglyMeasurable_of_tendsto_ae atTop (f := torusGridKernel L)
    (fun k ↦ (measurable_periodField L k _).aestronglyMeasurable)
    (torusGridKernel_tendsto_ae hL)

theorem memLp_torusGridKernel (hL : 0 < L) (k : ℕ) (hp : p ≠ 0) (hTop : p ≠ ∞)
    (hp' : p.toReal < 3) : MemLp (torusGridKernel L k) p (volume.restrict (periodCell L)) :=
  (memLp_torusMajorant L hp hTop hp').mono'
    (measurable_periodField L k _).aestronglyMeasurable (torusGridKernel_domination hL k)

theorem memLp_torusGreen (hL : 0 < L) (hp : p ≠ 0) (hTop : p ≠ ∞) (hp' : p.toReal < 3) :
    MemLp (torusGreen L) p (volume.restrict (periodCell L)) :=
  (memLp_torusMajorant L hp hTop hp').mono'
    (torusGreen_measurable hL) (torusGreen_domination hL)

theorem torusGridKernel_power_limit (hL : 0 < L) (hp : p ≠ 0) (hTop : p ≠ ∞)
    (hp' : p.toReal < 3) :
    Tendsto (fun k ↦ ∫ y in periodCell L, ‖torusGridKernel L k y - torusGreen L y‖ ^ p.toReal)
      atTop (𝓝 0) := by
  have hpos := ENNReal.toReal_pos hp hTop
  let F := fun (k : ℕ) y ↦ ‖torusGridKernel L k y - torusGreen L y‖ ^ p.toReal
  let g := fun y ↦ ‖2 * torusMajorant y‖ ^ p.toReal
  have hi : IntegrableOn g (periodCell L) volume :=
    ((memLp_torusMajorant L hp hTop hp').const_mul 2).integrable_norm_rpow hp hTop
  have hm (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (periodCell L)) := by
    have hu := (memLp_torusGridKernel hL k hp hTop hp').aestronglyMeasurable
    exact ((hu.sub (torusGreen_measurable hL)).norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hb (k : ℕ) : ∀ᵐ y ∂volume.restrict (periodCell L), ‖F k y‖ ≤ g y := by
    filter_upwards [torusGridKernel_domination hL k, torusGreen_domination hL] with y hk hy
    unfold F g
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p.toReal)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hpos.le
    rw [Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans ((add_le_add hk hy).trans
      ((two_mul _).symm.le.trans (le_abs_self _)))
  have ht := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun _ ↦ (0 : ℝ)) g hm hi hb (by
      filter_upwards [torusGridKernel_tendsto_ae hL] with y hy
      have he := (hy.sub (tendsto_const_nhds (x := torusGreen L y))).norm
      rw [sub_self, norm_zero] at he
      exact he.rpow_const_nhds_zero hpos)
  rw [integral_zero] at ht
  exact ht

theorem torusGridKernel_tendsto_Lp (hL : 0 < L) [Fact (1 ≤ p)]
    (hp : p ≠ 0) (hTop : p ≠ ∞) (hp' : p.toReal < 3) :
    Tendsto (fun k ↦ (memLp_torusGridKernel hL k hp hTop hp').toLp (torusGridKernel L k))
      atTop (𝓝 ((memLp_torusGreen hL hp hTop hp').toLp (torusGreen L))) :=
  tendsto_toLp_of_integral_power hp hTop (fun k ↦ memLp_torusGridKernel hL k hp hTop hp')
    (memLp_torusGreen hL hp hTop hp') (torusGridKernel_power_limit hL hp hTop hp')

/-- Convergence in the norm of the actual real L² space for volume on
the entire physical fundamental cube, without excising the pole. -/
theorem torusGridKernel_tendsto_L2 (hL : 0 < L) :
    Tendsto (fun k ↦ (memLp_torusGridKernel hL k (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      (by norm_num)).toLp (torusGridKernel L k)) atTop
      (𝓝 ((memLp_torusGreen hL (p := 2) two_ne_zero ENNReal.ofNat_ne_top
        (by norm_num)).toLp (torusGreen L))) :=
  torusGridKernel_tendsto_Lp hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num)

end SeedCore.V5.B8Delta
