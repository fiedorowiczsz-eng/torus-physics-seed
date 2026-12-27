import SeedCore.V5.Green.B8ExactDynamics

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

open B8Green (KernelSpace ThreeTorus torusMeasure)
open B8Multiplier (F parseval)
open MeasureTheory UnitAddTorus

local instance measure_B8ContinuousEnergy : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8ContinuousEnergy : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


def viewed (m r : ℝ) (N : ℕ) (w : Data3) (δ s : ℝ) (q : Channel) : KernelSpace :=
  let v := fun n => interpolant N (scheme m r N w (signedStep s δ) n) q
  blend (fraction s δ) (v (ticks s δ)) (v (ticks s δ+1))

variable {T δ s c : ℝ} {w : Data3}

theorem bracketing {N : ℕ} (h : CFL c N δ) (hd : 0 < δ) (hs : |s| ≤ T) :
    let t := signedStep s δ
    let a := fraction s δ
    let n := ticks s δ
    0 ≤ a ∧ a ≤ 1 ∧ |t| = δ ∧ (n:ℝ)*t + a*t = s ∧ CFL c N t ∧
    (n:ℝ) * |t| ≤ T+1 ∧ (((n+1:ℕ):ℝ) * |t| ≤ T+1) ∧
    dist ((n:ℝ)*t) s ≤ δ ∧ dist (((n+1:ℕ):ℝ)*t) s ≤ δ := by
  intro t a n
  obtain ⟨hu,hv,ht,he,h₀,h₁⟩ :=
    partition hd ((le_abs_self δ).trans h.lattice.2.2) hs
  have hh : CFL c N t := ⟨h.1,h.2.1,ht.le.trans ((le_abs_self _).trans h.2.2)⟩
  have hn : (n:ℝ)*t + a*t = s := he
  refine ⟨hu,hv,ht,he,hh,h₀.trans (le_add_of_nonneg_right zero_le_one),
    by push_cast; exact h₁,?_,?_⟩
  · rw [Real.dist_eq,← hn,sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg hu,ht]
    exact mul_le_of_le_one_left hd.le hv
  · rw [Real.dist_eq,← hn,Nat.cast_succ,add_mul,add_sub_add_left_eq_sub,← sub_mul,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hv),ht]
    exact mul_le_of_le_one_left hd.le (sub_le_self _ hu)

theorem one_uniform (hw : FiniteEnergy w) (hr : RealData w) (m r c : ℝ) (ht : 0 ≤ T)
    {ε : ℝ} (he : 0 < ε) (q : Channel) :
    ∀ᶠ N in atTop, ∀ δ : ℝ, 0 < δ → CFL c N δ → ∀ s : ℝ, |s| ≤ T →
      ‖viewed m r N w δ s q - solution hw m s q‖ < ε := by
  let f (s : ℝ) := solution hw m s q
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (-(T+1)) (T+1)) (f := f) (solution_continuous hw m q).continuousOn
  obtain ⟨η,hη,hf⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/3) (by positivity)
  have hc : ∀ᶠ N in atTop, c * meshH N < η :=
    (hlim.const_mul c).eventually (gt_mem_nhds (by simpa using hη : c * 0 < η))
  filter_upwards [strong hw hr m r c (show 0 ≤ T+1 by positivity) (show 0 < ε/3 by positivity),hc]
    with N hN hηN
  intro δ hd h s hs
  obtain ⟨ha,hb,_,_,hp,h₀,h₁,hu₀,hu₁⟩ := bracketing h hd hs
  let t := signedStep s δ
  have hm (n : ℕ) (hn : (n:ℝ) * |t| ≤ T+1) (hd' : dist ((n:ℝ)*t) s ≤ δ) :
      dist (interpolant N (scheme m r N w t n) q) (solution hw m s q) ≤ ε/3 + ε/3 := by
    refine (dist_triangle _ (solution hw m (n*t) q) _).trans (add_le_add ?_ ?_)
    · rw [dist_eq_norm]; exact (hN t hp n hn q).le
    exact (hf _ (abs_le.mp (clock hn)) _ (abs_le.mp (hs.trans (le_add_of_nonneg_right zero_le_one)))
      (hd'.trans_lt (((le_abs_self _).trans h.2.2).trans_lt hηN))).le
  have hz := blend_dist ha hb (hm _ h₀ hu₀) (hm _ h₁ hu₁)
  have heq (x : KernelSpace) : blend (fraction s δ) x x = x := by unfold blend; module
  rw [heq,dist_eq_norm] at hz
  exact hz.trans_lt (by linarith)

theorem uniform (hw : FiniteEnergy w) (hr : RealData w) (m r c : ℝ) (ht : 0 ≤ T)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ δ : ℝ, 0 < δ → CFL c N δ → ∀ s : ℝ, |s| ≤ T → ∀ q : Channel,
      ‖viewed m r N w δ s q - solution hw m s q‖ < ε := by
  filter_upwards [eventually_all.mpr (one_uniform hw hr m r c ht he)] with N hN
  exact fun δ hd h s hs q => hN q δ hd h s hs

end SeedCore.V5.B8Energy
