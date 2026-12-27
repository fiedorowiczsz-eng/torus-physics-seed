import SeedCore.V5.Green.B8DeltaTorusKernel
import SeedCore.V5.Green.B8DeltaWindow

/-!
Comparison between the periodic Green function and the Euclidean one.
A single relative estimate proves both the singularity at a fixed
physical period and the limit as the period tends to infinity.
-/

set_option autoImplicit false

noncomputable section

open Filter Real Asymptotics
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L ε A : ℝ} {x : R3}

theorem mem_period_window (hA : 2 ≤ A) (hs : A * ‖x‖ < L) :
    ∀ a, |x a| < L / 2 := by
  intro a
  have ha := PiLp.norm_apply_le x a
  rw [Real.norm_eq_abs] at ha
  linarith [mul_le_mul_of_nonneg_right hA (norm_nonneg x)]

theorem exists_torus_approximating_nodes (hL : 0 < L) (hx : x ∈ periodCell L) :
    ∃ i : ∀ k, Cube k, Tendsto (fun k ↦ grid (periodMesh L k) (i k)) atTop (𝓝 x) := by
  choose i hi _ using fun k ↦ periodField_node hL k hx
  refine ⟨i, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(periodMesh_tendsto L).eventually (gt_mem_nhds (half_pos hε))] with k hk
  change periodMesh L k < ε / 2 at hk
  rw [dist_eq_norm]
  linarith [hi k]

theorem torusGreen_window (hε : 0 < ε) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ L : ℝ, ∀ x : R3, x ≠ 0 → A * ‖x‖ < L →
      |‖x‖ * torusGreen L x - 1 / (4 * π)| ≤ ε := by
  obtain ⟨A, hA, hu⟩ := scaledGreen_window hε
  refine ⟨A, hA, ?_⟩
  intro L x hx hs
  have hL : 0 < L := lt_of_le_of_lt (mul_nonneg (by linarith) (norm_nonneg x)) hs
  have hmem := mem_period_window hA hs
  obtain ⟨i, hi⟩ := exists_torus_approximating_nodes hL (mem_periodCell_of_abs_lt hmem)
  have ht := scaledGreen_torus_tendsto hL hmem hx tendsto_id i hi
  refine le_of_tendsto (((hi.norm.mul ht).sub_const (1 / (4 * π))).abs) ?_
  have h₁ := (periodMesh_tendsto L).const_mul A
  rw [mul_zero] at h₁
  have h₂ := (hi.norm.const_mul A).add (periodMesh_tendsto L)
  rw [add_zero] at h₂
  have hn := norm_pos_iff.mpr hx
  filter_upwards [h₁.eventually (gt_mem_nhds (half_pos hn)),
    hi.norm.eventually (lt_mem_nhds (half_lt_self hn)), h₂.eventually (gt_mem_nhds hs)]
    with k hk hk'' hk'
  change A * ‖grid (periodMesh L k) (i k)‖ + periodMesh L k < L at hk'
  exact hu k _ (periodMesh_pos hL k) (i k) (le_trans (le_of_lt hk) (le_of_lt hk'')) (by linarith [periodMesh_width L k])

/-- The periodic kernel has exactly the free-space Coulomb coefficient
when approaching the pole from any direction. -/
theorem torusGreen_pole_limit (hL : 0 < L) :
    Tendsto (fun y : R3 ↦ ‖y‖ * torusGreen L y) (𝓝[≠] 0) (𝓝 (1 / (4 * π))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨A, hA, hu⟩ := torusGreen_window (half_pos hε)
  have ha : 0 < A := by linarith
  have ht : Tendsto (fun y : R3 ↦ ‖y‖) (𝓝[≠] 0) (𝓝 0) := by
    have h := continuous_norm.tendsto (0 : R3)
    rw [norm_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (div_pos hL ha))] with y hy hy'
  rw [Real.dist_eq]
  exact (hu L y hy ((lt_div_iff₀' ha).mp hy')).trans_lt (half_lt_self hε)

theorem torusGreen_pole_asymptotic (hL : 0 < L) :
    torusGreen L ~[𝓝[≠] (0 : R3)] green := by
  have hp : ∀ᶠ y in 𝓝[≠] (0 : R3), green y ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (green_pos hy).ne'
  rw [isEquivalent_iff_tendsto_one hp]
  have ht := (torusGreen_pole_limit hL).const_mul (4 * π)
  rw [mul_one_div_cancel (by positivity : 4 * π ≠ 0)] at ht
  exact ht.congr' (Eventually.of_forall fun y ↦ by
    simp only [Pi.div_apply, green, one_div, div_inv_eq_mul]
    ring)

theorem torusGreen_expanding_limit {α : Type*} {l : Filter α} {d : α → ℝ} {y : α → R3}
    (hd : Tendsto d l atTop) (hy : Tendsto y l (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun j ↦ torusGreen (d j) (y j)) l (𝓝 (green x)) := by
  have hp := hy.eventually_ne hx
  have ht : Tendsto (fun j ↦ ‖y j‖ * torusGreen (d j) (y j)) l (𝓝 (1 / (4 * π))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨A, _, hu⟩ := torusGreen_window (half_pos hε)
    have he := (hy.norm.const_mul A).eventually
      (gt_mem_nhds (show A * ‖x‖ < A * ‖x‖ + 1 by linarith))
    filter_upwards [hp, he, hd.eventually (eventually_ge_atTop (A * ‖x‖ + 1))] with j hj hj' hd'
    rw [Real.dist_eq]
    exact (hu _ _ hj (lt_of_lt_of_le hj' hd')).trans_lt (half_lt_self hε)
  have he := ht.div hy.norm (norm_ne_zero_iff.mpr hx)
  rw [show 1 / (4 * π) / ‖x‖ = green x by unfold green; ring] at he
  refine he.congr' ?_
  filter_upwards [hp] with j hj
  exact mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hj)

end SeedCore.V5.B8Delta
