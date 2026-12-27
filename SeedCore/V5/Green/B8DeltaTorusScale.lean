import SeedCore.V5.Green.B8DeltaTorusAsymptotic
import SeedCore.V5.Green.B8DeltaTorusUnique

/-!
Regular points of the chosen representative. Dilation and inversion through
the origin are inherited from the very same approximating finite grids.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L s : ℝ} {x : R3}

theorem torusGreen_continuousAt (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0) :
    ContinuousAt (torusGreen L) x := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hu⟩ := scaledGreen_torus_near hL hx hne (half_pos hε)
  filter_upwards [(isOpen_periodInterior L).eventually_mem hx, eventually_ne_nhds hne,
    Metric.ball_mem_nhds x hδ] with y hy hy' hd
  obtain ⟨i, hi⟩ := exists_torus_approximating_nodes hL (mem_periodCell_of_abs_lt hy)
  have ht := scaledGreen_torus_tendsto hL hy hy' tendsto_id i hi
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto ((ht.sub_const (torusGreen L x)).abs) ?_)
    (half_lt_self hε)
  filter_upwards [hu, hi.eventually (Metric.isOpen_ball.eventually_mem hd)] with k hk hki
  rw [Metric.mem_ball, dist_eq_norm] at hki
  exact (hk (i k) hki).le

theorem grid_period_scale (L s : ℝ) {k : ℕ} (i : Cube k) :
    grid (periodMesh (s * L) k) i = s • grid (periodMesh L k) i := by
  ext a
  simp only [grid_apply, PiLp.smul_apply, smul_eq_mul, periodMesh]
  ring

theorem scaledGreen_period_scale (L s : ℝ) {k : ℕ} (i : Cube k) :
    scaledGreen (periodMesh (s * L) k) i = scaledGreen (periodMesh L k) i / s := by
  simp only [scaledGreen, periodMesh]
  ring

theorem torusGreen_dilation (hL : 0 < L) (hs : 0 < s) (hx : x ∈ periodInterior L)
    (hne : x ≠ 0) :
    torusGreen (s * L) (s • x) = torusGreen L x / s := by
  obtain ⟨i, hi⟩ := exists_torus_approximating_nodes hL (mem_periodCell_of_abs_lt hx)
  have hu : s • x ∈ periodInterior (s * L) := by
    intro a
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hx a) hs
  have ht : Tendsto (fun k ↦ grid (periodMesh (s * L) k) (i k)) atTop (𝓝 (s • x)) := by
    simp only [grid_period_scale]
    exact hi.const_smul s
  have h := scaledGreen_torus_tendsto (mul_pos hs hL) hu (smul_ne_zero hs.ne' hne)
    tendsto_id i ht
  simp only [scaledGreen_period_scale] at h
  exact tendsto_nhds_unique h ((scaledGreen_torus_tendsto hL hx hne tendsto_id i hi).div_const s)

theorem grid_reflect_origin (hL : 0 < L) {k : ℕ} (i : Cube k)
    (hi : grid (periodMesh L k) i ∈ periodInterior L) :
    grid (periodMesh L k) (displacement i (center k)) = -grid (periodMesh L k) i := by
  let d := displacement i (center k)
  have hd : i - center k + d = center k := by unfold d displacement; abel
  ext a
  change grid (periodMesh L k) d a = -grid (periodMesh L k) i a
  have he := grid_shift_cases (periodMesh L k) i d a
  dsimp only at he
  rw [hd, grid_center, PiLp.zero_apply, periodMesh_width] at he
  have hb := abs_lt.mp (hi a)
  have hc := abs_le.mp (grid_in_closed_period (periodMesh_pos hL k) (periodMesh_width L k) d a)
  rcases he with he | he | he <;> linarith

theorem torusGreen_even (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0) :
    torusGreen L (-x) = torusGreen L x := by
  obtain ⟨i, hi⟩ := exists_torus_approximating_nodes hL (mem_periodCell_of_abs_lt hx)
  let d := fun k ↦ displacement (i k) (center k)
  have hd : Tendsto (fun k ↦ grid (periodMesh L k) (d k)) atTop (𝓝 (-x)) := by
    refine hi.neg.congr' ?_
    filter_upwards [hi.eventually ((isOpen_periodInterior L).eventually_mem hx)] with k hk
    exact (grid_reflect_origin hL _ hk).symm
  have hu : -x ∈ periodInterior L := by
    intro a
    rw [PiLp.neg_apply, abs_neg]
    exact hx a
  have ht := scaledGreen_torus_tendsto hL hu (neg_ne_zero.mpr hne) tendsto_id d hd
  refine tendsto_nhds_unique ht ((scaledGreen_torus_tendsto hL hx hne tendsto_id i hi).congr
    fun k ↦ ?_)
  rw [scaledGreen, scaledGreen, show d k = displacement (i k) (center k) from rfl,
    pointGreen_displacement]
  exact congrArg (fun z ↦ z / periodMesh L k) (chargeGreen_symm (m := k) (center k) (i k))

end SeedCore.V5.B8Delta
