import SeedCore.V5.Green.B8DeltaTorusSample
import SeedCore.V5.Green.B8DeltaTorusCells

/-!
The continuous origin parameter in the shifted averages gives exactly
the SEED inverse at every physical node. The same quadrature gives the
translation invariance of the actual volume mean on the fundamental cube.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Metric
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L h : ℝ} {k : ℕ} {f : R3 → ℝ}

theorem cubePeriodic.congr_coords (hp : cubePeriodic L f) {x y : R3}
    (he : ∀ a, ∃ z : ℤ, x a = y a + z * L) : f x = f y := by
  choose z hz using he
  let v := fun a ↦ z a • (L • axes a)
  have he' : x = y + (v 0 + v 1 + v 2) := by
    ext a
    rw [hz a]
    fin_cases a <;> simp [v, axes, zsmul_eq_mul]
  rw [he']
  exact (((hp 0).zsmul (z 0)).add_period ((hp 1).zsmul (z 1)) |>.add_period
    ((hp 2).zsmul (z 2))) y

theorem cubePeriodic.grid_shift (hp : cubePeriodic L f) (hw : ((k : ℝ) + 1) * h = L)
    (p i : Cube k) :
    f (grid h (p - center k + i)) = f (grid h i + grid h p) := by
  apply hp.congr_coords
  intro a
  rw [PiLp.add_apply]
  have he := grid_shift_cases h p i a
  dsimp only at he
  rw [hw] at he
  rcases he with he | he | he
  · exact ⟨0, by simpa using he⟩
  · exact ⟨1, by simpa using he⟩
  · exact ⟨-1, by push_cast; linarith⟩

theorem meshNewton_eq_torusSample (hL : 0 < L) (hp : cubePeriodic L f) (p : Cube k) :
    meshNewton k (periodMesh L k) f p = torusSample L k f (grid (periodMesh L k) p) := by
  let h := periodMesh L k
  rw [meshNewton_eq, torusSample, sampledPotential_eq k (periodMesh_pos hL k)]
  let v := p - center k
  have heq : (∑ i : Cube k, chargeGreen (m := k) p i * f (grid h i)) =
      ∑ i : Cube k, pointGreen k i * f (grid h i + grid h p) := by
    refine (Equiv.sum_comp (Equiv.addLeft v)
      (fun i ↦ chargeGreen (m := k) p i * f (grid h i))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he := chargeGreen_translation (m := k) (center k) i (p - center k)
    rw [sub_add_cancel] at he
    exact congrArg₂ (· * ·) he (hp.grid_shift (periodMesh_width L k) p i)
  exact congrArg (fun z : ℝ ↦ z * h ^ 2) heq

/-- Uniform second-order approximation for the given density itself. -/
theorem meshNewton_periodic_source_rate (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 4 f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ i : Cube k,
      |meshNewton k (periodMesh L k) f i - torusPotential L f (grid (periodMesh L k) i)| ≤
        D * periodMesh L k ^ 2 := by
  obtain ⟨D, hD, hd⟩ := torusSample_rate hL hp hf
  refine ⟨D, hD, ?_⟩
  intro k i
  rw [meshNewton_eq_torusSample hL hp]
  exact hd k _

theorem period_gridMean_limit (hL : 0 < L) (hf : Continuous f) :
    Tendsto (fun k ↦ gridMean k (periodMesh L k) f) atTop (𝓝 (periodMean L f)) := by
  refine ((period_cellSum_limit hL hf).div_const (L ^ 3)).congr'
    (Eventually.of_forall fun k ↦ ?_)
  have hh := periodMesh_pos hL k
  have hw : L ^ 3 = (((k : ℝ) + 1) * periodMesh L k) ^ 3 :=
    congrArg (fun z : ℝ ↦ z ^ 3) (periodMesh_width L k).symm
  change cellSum k (periodMesh L k) f / L ^ 3 = gridMean k (periodMesh L k) f
  rw [gridMean, cellSum, ← Finset.mul_sum, cube_card, hw, mul_pow]
  push_cast
  field_simp

theorem shiftedMean_diff_tendsto (hL : 0 < L) (hp : cubePeriodic L f) (hf : Continuous f) (x : R3) :
    Tendsto (fun k ↦ shiftedMean k (periodMesh L k) f x - gridMean k (periodMesh L k) f)
      atTop (𝓝 0) := by
  have hu := (isCompact_closedBall (0 : R3) (L + 2)).uniformContinuousOn_of_continuous
    hf.continuousOn
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuousOn_iff.mp hu _ (half_pos hε)
  filter_upwards [(periodMesh_tendsto L).eventually (gt_mem_nhds (half_pos hδ)),
    (periodMesh_tendsto L).eventually (ge_mem_nhds one_pos)] with k hk hk'
  change periodMesh L k < δ / 2 at hk
  change periodMesh L k ≤ 1 at hk'
  have hh := periodMesh_pos hL k
  have hw := periodMesh_width L k
  obtain ⟨y, hy, hv⟩ := (shiftedMean_periodic hp hw).representative hh x
  rw [mem_closedBall, dist_zero_right] at hy
  have hb (i : Cube k) :
      |f (grid (periodMesh L k) i + y) - f (grid (periodMesh L k) i)| ≤ ε / 2 := by
    have hg : ‖grid (periodMesh L k) i‖ ≤ L := by
      obtain ⟨a, ha⟩ := exists_large_coord (grid (periodMesh L k) i)
      exact ha.trans ((grid_coord_half_period hh i a).trans_eq hw)
    rw [← Real.dist_eq]
    refine (he _ ?_ _ ?_ ?_).le
    · rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (by linarith)
    · rw [mem_closedBall, dist_zero_right]
      linarith
    · rw [dist_eq_norm, add_sub_cancel_left]
      linarith
  have hn : 0 < (Fintype.card (Cube k) : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, ← hv, shiftedMean, gridMean, gridMean, ← sub_div, abs_div,
    abs_of_pos hn, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [div_le_iff₀ hn]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ ↦ hb i)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]))

theorem periodMean_translate (hL : 0 < L) (hp : cubePeriodic L f) (hf : Continuous f) (x : R3) :
    periodMean L (fun y ↦ f (y + x)) = periodMean L f := by
  have he := (period_gridMean_limit hL (f := fun y ↦ f (y + x)) (by fun_prop)).sub
    (period_gridMean_limit hL hf)
  exact sub_eq_zero.mp (tendsto_nhds_unique he (shiftedMean_diff_tendsto hL hp hf x))

end SeedCore.V5.B8Delta
