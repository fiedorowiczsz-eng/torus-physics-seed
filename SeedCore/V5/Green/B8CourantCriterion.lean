import SeedCore.V5.Green.B8CornerGrowth

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

namespace EdgeCFL
open scoped Real

/-- Family of CFL conditions necessary and sufficient for convergence
on every fixed, real, transverse input of finite energy on a nontrivial
compact time interval. L² is taken in space, the supremum in time.
No assertion here requires a fixed ratio of step sizes. -/
def Universal (t : ℕ → ℝ) (m r T : ℝ) :=
  ∀ (w : Data3) (hw : FiniteEnergy w), RealData w → Transverse w →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ s : ℝ, |s| ≤ T → ∀ q : Channel,
      ‖viewed m r N w (t N) s q - solution hw m s q‖ < ε

variable {t : ℕ → ℝ}

theorem stable (ht : Margin t) (htp : ∀ᶠ N in atTop, 0 < t N) (m r : ℝ)
    {T : ℝ} (hT : 0 ≤ T) : Universal t m r T := by
  obtain ⟨c,hc⟩ := ht
  intro w hw hr _ ε hε
  filter_upwards [B8Energy.uniform hw hr m r c hT hε,htp,hc] with N hN hp h
  exact hN _ hp h

/-- The unstable subsequence and initial data are independent of mass and
Wilson coupling. The blow-up occurs in the electric channel, on actual ticks
with time tending to zero. -/
theorem unstable (ht : ¬ Margin t) (ht₀ : Tendsto t atTop (𝓝 0))
    (htp : ∀ᶠ N in atTop, 0 < t N) :
    ∃ (w : Data3) (hw : FiniteEnergy w), RealData w ∧ Transverse w ∧
      ∃ (b : ℕ → ℕ) (s : ℕ → ℝ), StrictMono b ∧ (∀ j, 0 < s j) ∧ Tendsto s atTop (𝓝 0) ∧
        (∀ j, s j = ((j:ℝ)+1)^2 * t (b j)) ∧ ∀ m r : ℝ,
        Tendsto (fun j => ‖viewed m r (b j) w (t (b j)) (s j) (.electric 0) -
          solution hw m (s j) (.electric 0)‖) atTop atTop := by
  obtain ⟨f,hf,hi,hs⟩ := sparse_samples ht ht₀ htp
  let b : Choice t := ⟨f,hf,hi,hs⟩
  refine ⟨b.datum,b.finite,b.real,b.transverse,b.grid,b.time,b.grow,b.time_positive,b.time_small,
    fun j => ?_,fun m r => ?_⟩
  · simp [Choice.time,count]
  · refine tendsto_atTop_mono (b.error_lower m r) (tendsto_atTop.2 fun C => ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (8 * (C + 2*factor 0)))] with j hj
    linarith

theorem sharp_CFL (ht₀ : Tendsto t atTop (𝓝 0)) (htp : ∀ᶠ N in atTop, 0 < t N)
    (m r : ℝ) {T : ℝ} (hT : 0 < T) : Universal t m r T ↔ Margin t := by
  refine ⟨?_,fun h => stable h htp m r hT.le⟩
  intro h
  by_contra hb
  obtain ⟨w,hw,hr,hg,b,s,hm,hp,hs,_,hu⟩ := unstable hb ht₀ htp
  obtain ⟨j,h₁,h₂,h₃⟩ := ((hm.tendsto_atTop.eventually (h w hw hr hg 1 one_pos)).and
    ((hs.eventually (gt_mem_nhds hT)).and ((hu m r).eventually (eventually_ge_atTop 1)))).exists
  exact (h₁ (s j) (by rw [abs_of_pos (hp _)]; exact h₂.le) (.electric 0)).not_ge h₃

end EdgeCFL
end SeedCore.V5.B8Energy
