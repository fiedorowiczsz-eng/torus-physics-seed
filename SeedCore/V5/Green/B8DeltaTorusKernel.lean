import SeedCore.V5.Green.B8DeltaTorusCells
import SeedCore.V5.Green.B8DeltaTorusSample
import SeedCore.V5.Green.B8DeltaPeriodize

/-!
The Green function on a fixed physical torus. First identify limits of
local averages by comparing the inverses of two finite grids. Then use
the oscillation bound to prove convergence at every interior regular point.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L ε : ℝ} {x : R3}

theorem mem_periodCell_of_abs_lt (hx : ∀ a, |x a| < L / 2) : x ∈ periodCell L :=
  mem_periodCell.mpr fun a ↦ ⟨(abs_lt.mp (hx a)).1.le, (abs_lt.mp (hx a)).2⟩

theorem torusGrid_approx (hL : 0 < L) (hx : ∀ a, |x a| < L / 2) (hne : x ≠ 0) (hε : 0 < ε) :
    ∃ z δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ i : Cube k,
      ‖grid (periodMesh L k) i - x‖ < δ → |scaledGreen (periodMesh L k) i - z| < ε := by
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra! h
    exact hne (by ext a; exact h a)
  let ρ := |x b| / 3
  have hr : 0 < ρ := div_pos (abs_pos.mpr hb) (by norm_num)
  have hr' : ρ < L / 2 := by unfold ρ; linarith [hx b]
  let M := 6 * (fieldConstant / ρ ^ 2)
  have hM : 0 < M := mul_pos (by norm_num) (div_pos fieldConstant_pos (by positivity))
  let δ := min ρ ((ε / 2) / M)
  have hδ : 0 < δ := lt_min hr (by positivity)
  have hsmall : M * δ ≤ ε / 2 := (le_div_iff₀' hM).mp (min_le_right _ _)
  obtain ⟨g, hp, hg, hnn, hs, h₁⟩ := exists_periodic_bump hL hx hδ
  have ht := period_cellSum_limit hL hg.continuous
  rw [h₁] at ht
  have hu := torusSample_tendsto hL hp hg 0
  simp only [torusSample_zero] at hu
  have hv := hu.div ht one_ne_zero
  rw [div_one] at hv
  refine ⟨torusPotential L g 0, δ, hδ, ?_⟩
  filter_upwards [periodMesh_fits hr hr',
    (periodMesh_tendsto L).eventually (ge_mem_nhds (by positivity : 0 < ρ / 32)),
    ht.eventually (lt_mem_nhds one_pos), Metric.tendsto_nhds.mp hv _ (half_pos hε)]
    with k hfit hk hpos hv'
  change periodMesh L k ≤ ρ / 32 at hk
  change 0 < cellSum k (periodMesh L k) g at hpos
  have hh := hfit.1
  have hwidth : ρ ≤ (↑(k / 2) : ℝ) * periodMesh L k := by linarith [hfit.2.2]
  intro i hi
  have he : |scaledGreen (periodMesh L k) i -
      sampledPotential k (periodMesh L k) g / cellSum k (periodMesh L k) g| ≤ ε / 2 := by
    apply scaledGreen_average hh hnn hpos i
    intro w hw
    exact (scaledGreen_oscillation hh (by linarith : 32 * periodMesh L k ≤ ρ) hwidth
      (show 3 * ρ ≤ |x b| by unfold ρ; linarith) (min_le_left _ _) hi.le
      (hs _ (grid_in_closed_period hh (periodMesh_width L k) w) hw).le).trans hsmall
  simp only [Pi.div_apply] at hv'
  rw [Real.dist_eq] at hv'
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt he hv').trans_eq (add_halves ε))

theorem torusGridKernel_cauchy (hL : 0 < L) (hx : ∀ a, |x a| < L / 2) (hne : x ≠ 0) :
    CauchySeq (fun k ↦ torusGridKernel L k x) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨z, δ, hδ, hu⟩ := torusGrid_approx hL hx hne (half_pos hε)
  have ht : ∀ᶠ k in atTop, |torusGridKernel L k x - z| < ε / 2 := by
    filter_upwards [hu, (periodMesh_tendsto L).eventually (gt_mem_nhds (half_pos hδ))]
      with k hk hsmall
    change periodMesh L k < δ / 2 at hsmall
    obtain ⟨i, hi, he⟩ := periodField_node hL k (mem_periodCell_of_abs_lt hx)
    rw [torusGridKernel, he]
    exact hk i (by linarith)
  obtain ⟨N, hn⟩ := eventually_atTop.1 ht
  refine ⟨N, ?_⟩
  intro m hm n hn'
  rw [Real.dist_eq]
  have h := hn n hn'
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hn m hm) h).trans_eq (add_halves ε))

/-- A representative on the fundamental cube. Values at the pole and the
boundary are immaterial for the volume measure. -/
def torusGreen (L : ℝ) (x : R3) := limUnder atTop (fun k ↦ torusGridKernel L k x)

theorem torusGridKernel_tendsto (hL : 0 < L) (hx : ∀ a, |x a| < L / 2) (hne : x ≠ 0) :
    Tendsto (fun k ↦ torusGridKernel L k x) atTop (𝓝 (torusGreen L x)) :=
  (torusGridKernel_cauchy hL hx hne).tendsto_limUnder

theorem torusGridKernel_tendsto_ae (hL : 0 < L) :
    ∀ᵐ y ∂volume.restrict (periodCell L),
      Tendsto (fun k ↦ torusGridKernel L k y) atTop (𝓝 (torusGreen L y)) := by
  filter_upwards [periodCell_ae_interior L, (volume.restrict (periodCell L)).ae_ne (0 : R3)]
    with y hy hn
  exact torusGridKernel_tendsto hL hy hn

theorem scaledGreen_torus_near (hL : 0 < L) (hx : ∀ a, |x a| < L / 2) (hne : x ≠ 0)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ i : Cube k,
      ‖grid (periodMesh L k) i - x‖ < δ →
        |scaledGreen (periodMesh L k) i - torusGreen L x| < ε := by
  obtain ⟨z, δ, hδ, hu⟩ := torusGrid_approx hL hx hne (by positivity : 0 < ε / 3)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hu, (periodMesh_tendsto L).eventually (gt_mem_nhds (half_pos hδ)),
    Metric.tendsto_nhds.mp (torusGridKernel_tendsto hL hx hne) _ (by positivity : 0 < ε / 3)]
    with k hk hs ht
  change periodMesh L k < δ / 2 at hs
  obtain ⟨j, hj, he⟩ := periodField_node hL k (mem_periodCell_of_abs_lt hx)
  rw [Real.dist_eq, torusGridKernel, he, abs_lt] at ht
  intro i hi
  have h₁ := abs_lt.mp (hk j (by linarith))
  have h₂ := abs_lt.mp (hk i hi)
  rw [abs_lt]
  constructor <;> linarith

theorem scaledGreen_torus_tendsto {α : Type*} {l : Filter α} {K : α → ℕ}
    (hL : 0 < L) (hx : ∀ a, |x a| < L / 2) (hne : x ≠ 0)
    (hK : Tendsto K l atTop) (i : ∀ j, Cube (K j))
    (hi : Tendsto (fun j ↦ grid (periodMesh L (K j)) (i j)) l (𝓝 x)) :
    Tendsto (fun j ↦ scaledGreen (periodMesh L (K j)) (i j)) l (𝓝 (torusGreen L x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hu⟩ := scaledGreen_torus_near hL hx hne hε
  filter_upwards [hK.eventually hu, Metric.tendsto_nhds.mp hi δ hδ] with j hj hj'
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hj'
  exact hj (i j) hj'

end SeedCore.V5.B8Delta
