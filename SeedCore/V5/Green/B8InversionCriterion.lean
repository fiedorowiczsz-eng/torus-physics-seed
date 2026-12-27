import SeedCore.V5.Green.B8FixedPeriod
import SeedCore.V5.Green.B8FixedStep

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian Metric

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {f : X → ℝ}

theorem origin_test (hp : ∀ᶠ j in atTop, 0 < h j) (hi : Inverts N h)
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    Tendsto (fun j => potential (cell (N j) (h j)) (fun x => -Δ f x) 0)
      atTop (𝓝 (f 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hp,hi f hf hs ε hε] with j hj hv
  have hh : (0 : Site) ∈ box (N j+1) := by
    intro i
    rw [Pi.zero_apply,Int.cast_zero,abs_zero]
    positivity
  have he := hv _ hh
  rw [one_grid _ hj ((lap_continuous hf).integrable_of_hasCompactSupport (lap_compact hs)),
    show position (h j) 0 = 0 by ext i; simp [position]] at he
  rwa [Real.dist_eq]

theorem compact_shrink (hs : HasCompactSupport f) : HasCompactSupport (shrink f) := by
  obtain ⟨B,hB⟩ := hs.isCompact.isBounded.subset_ball (0:X)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) B)
  intro x hx
  have he := mem_ball_zero_iff.mp
    (hB (subset_closure (show (2:ℝ) • x ∈ Function.support f from hx)))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  rw [mem_closedBall_zero_iff]
  linarith [norm_nonneg x]

theorem lap_located {x : X} (hx : Δ f x ≠ 0) : x ∈ tsupport f := by
  apply support_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) 2
  intro hn
  change iteratedFDeriv ℝ 2 f x = 0 at hn
  apply hx
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,hn]

theorem mesh_forced (hp : ∀ᶠ j in atTop, 0 < h j) (hi : Inverts N h) :
    Tendsto h atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,hp⟩
  intro ε hε
  let ψ : ContDiffBump (0:X) := ⟨ε/4,ε/2,by positivity,by linarith⟩
  let g : X → ℝ := ψ
  have h₀ : g 0 = 1 := ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)
  have hc : ContDiff ℝ 2 g := ψ.contDiff
  have he := origin_test hp hi hc ψ.hasCompactSupport
  have he' := origin_test hp hi (show ContDiff ℝ 2 (shrink g) from
    hc.comp (f := fun x => (2:ℝ) • x) (by fun_prop)) (compact_shrink ψ.hasCompactSupport)
  rw [h₀] at he
  rw [show shrink g 0 = 1 by rw [shrink,smul_zero,h₀]] at he'
  filter_upwards [hp,he.eventually (gt_mem_nhds (show (1:ℝ) < 3/2 by norm_num)),
    he'.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num))] with j hj ha hb
  rw [Real.dist_eq,sub_zero,abs_of_pos hj]
  by_contra! hbad
  have hl (x : X) (hx : Δ g x ≠ 0) : ‖x‖ < h j := by
    have hu : x ∈ tsupport ψ := lap_located hx
    rw [ψ.tsupport_eq,mem_closedBall_zero_iff] at hu
    change ‖x‖ ≤ ε/2 at hu
    linarith
  linarith [wrong_scale (N j) hj hc hl]

/-- Sharp characterization for the finite-volume source projection.
No a priori rate or relative growth of the two scales is needed. -/
theorem inversion_iff (hp : ∀ᶠ j in atTop, 0 < h j) : Inverts N h ↔ Refinement N h := by
  refine ⟨fun hi => ⟨mesh_forced hp hi,width_forced hp hi⟩,?_⟩
  exact fun H _ hf hs _ hε => invert_period H hf hs hε

end SeedCore.V5.B8PhysicalGreen
