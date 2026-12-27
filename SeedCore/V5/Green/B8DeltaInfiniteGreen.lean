import SeedCore.V5.Green.B8DeltaIntegerComparison

/-!
Limit at fixed lattice spacing, including the diagonal. The limit
solves the positive lattice Poisson equation at every integer site.
Its far field has the continuum coefficient in every direction.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

def infiniteGreen (m : Z3) := limUnder atTop (fun k ↦ finiteRemainder k m)

theorem finiteRemainder_cauchy (m : Z3) : CauchySeq (fun k ↦ finiteRemainder k m) := by
  obtain ⟨D, _, hu⟩ := finiteRemainder_comparison
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  have he : ∀ᶠ k in atTop, 8 ≤ width k ∧ ‖integerPoint m‖ < width k / 4 + 1 ∧
      D / width k ^ 3 < ε := by
    filter_upwards [width_tendsto.eventually (eventually_ge_atTop (8 + 4 * ‖integerPoint m‖)),
      (width_inverse_cube D).eventually (gt_mem_nhds hε)] with k hk he
    exact ⟨by linarith [norm_nonneg (integerPoint m)], by linarith, he⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨N, fun k hk j hj ↦ ?_⟩
  rw [Real.dist_eq]
  rcases le_total k j with h | h
  · obtain ⟨h₁, h₂, h₃⟩ := hN k hk
    exact (hu k j h₁ h m h₂).trans_lt h₃
  · rw [abs_sub_comm]
    obtain ⟨h₁, h₂, h₃⟩ := hN j hj
    exact (hu j k h₁ h m h₂).trans_lt h₃

theorem finiteRemainder_tendsto (m : Z3) :
    Tendsto (fun k ↦ finiteRemainder k m) atTop (𝓝 (infiniteGreen m)) :=
  (finiteRemainder_cauchy m).tendsto_limUnder

theorem finiteRemainder_rate :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 8 ≤ width k → ∀ m : Z3, ‖integerPoint m‖ < width k / 4 + 1 →
      |finiteRemainder k m - infiniteGreen m| ≤ D / width k ^ 3 := by
  obtain ⟨D, hd, hu⟩ := finiteRemainder_comparison
  refine ⟨D, hd, ?_⟩
  intro k hk m hm
  exact le_of_tendsto (tendsto_const_nhds.sub (finiteRemainder_tendsto m)).abs
    ((eventually_ge_atTop k).mono (fun j hj ↦ hu k j hk hj m hm))

theorem smoothVolume_tendsto (x : R3) :
    Tendsto (fun k ↦ smoothVolume (width k) x) atTop (𝓝 0) := by
  have ht := width_tendsto.inv_tendsto_atTop
  have hu := ht.smul_const x
  rw [zero_smul] at hu
  have he := ht.mul ((unitRegular_contDiff.continuous.tendsto 0).comp hu)
  rw [zero_mul] at he
  exact he

theorem finiteKernel_tendsto (m : Z3) :
    Tendsto (fun k ↦ finiteKernel k m) atTop (𝓝 (infiniteGreen m)) := by
  have he := (finiteRemainder_tendsto m).add (smoothVolume_tendsto (integerPoint m))
  simpa only [finiteRemainder, Pi.sub_apply, Function.comp_apply, sub_add_cancel, add_zero] using he

theorem infiniteGreen_lap (m : Z3) : integerLap infiniteGreen m = integerSource m := by
  have he : Tendsto (fun k ↦ integerLap (finiteKernel k) m) atTop
      (𝓝 (integerLap infiniteGreen m)) := by
    unfold integerLap
    apply tendsto_finsetSum
    intro a _
    exact (((finiteKernel_tendsto m).const_mul 2).sub (finiteKernel_tendsto (m + integerAxis a))).sub
      (finiteKernel_tendsto (m - integerAxis a))
  have hu := tendsto_const_nhds (x := integerSource m) |>.sub (width_inverse_cube 1)
  rw [sub_zero] at hu
  refine tendsto_nhds_unique he (hu.congr' ?_)
  filter_upwards [width_tendsto.eventually (eventually_gt_atTop (2 * ‖integerPoint m‖))]
    with k hk
  exact (integerLap_finiteKernel (k := k) (m := m) (by change _ < width k / 2; linarith)).symm

theorem infiniteGreen_coulomb_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : Z3,
      |infiniteGreen m - 1 / (4 * π * ‖integerPoint m‖)| ≤ B / (‖integerPoint m‖ + 1) ^ 3 := by
  obtain ⟨B, hb, hB⟩ := finiteRemainder_near
  refine ⟨B, hb, ?_⟩
  intro m
  refine le_of_tendsto ((finiteRemainder_tendsto m).sub_const (green (integerPoint m))).abs ?_
  filter_upwards [width_tendsto.eventually (eventually_gt_atTop (2 * ‖integerPoint m‖))]
    with k hk
  exact hB k m (by linarith)

end SeedCore.V5.B8Delta
