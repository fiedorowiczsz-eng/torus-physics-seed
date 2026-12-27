import SeedCore.V5.Green.B8TemporalOrder
import SeedCore.V5.Green.B8ContinuousEnergy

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

local instance measure_B8Timed : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Timed : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


def norm3 (w : Data3) := Real.sqrt (∑' k, weight3 w k^2)

def interpolatedCost (m r c T : ℝ) :=
  constant m r c (T+1) + 2 * (4+|m|+3*|r|)^3 * factor c

theorem physical_time_order {w : Data3} (hw : ThreeDerivatives w) (hr : RealData w)
    {c δ s T : ℝ} {N : ℕ} (h : CFL c N δ) (hd : 0 < δ) (hs : |s| ≤ T)
    (m r : ℝ) (q : Channel) :
    ‖viewed m r N w δ s q - solution hw.finite m s q‖ ≤
      interpolatedCost m r c T * (meshH N^2 + |r| * meshH N + δ^2) * norm3 w := by
  let t := signedStep s δ
  let n := ticks s δ
  let a := fraction s δ
  obtain ⟨ha,hb,ht,he,hp,h₀,h₁,_,_⟩ := bracketing h hd hs
  have hh (i : ℕ) (hi : (i:ℝ) * |t| ≤ T+1) :
      dist (interpolant N (scheme m r N w t i) q) (solution hw.finite m (i*t) q) ≤
        constant m r c (T+1) * loss r N t * norm3 w := by
    rw [dist_eq_norm]
    exact regular_order hw hr hp hi m r q
  have hu := blend_dist ha hb (hh n h₀) (hh (n+1) h₁)
  have heq : (n:ℝ)*t + a*t = s := he
  have hd' := exact_series hw h.2.1 ha hb m r ((n:ℝ)*t) t q
  rw [← dist_eq_norm,heq,show (n:ℝ)*t+t = ((n+1:ℕ):ℝ)*t by push_cast; ring] at hd'
  rw [← dist_eq_norm]
  refine (dist_triangle _ _ _).trans ((add_le_add hu hd').trans ?_)
  have ht2 : t^2 = δ^2 := by rw [← sq_abs t,ht]
  rw [loss,spatial,ht2,interpolatedCost,add_mul,add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (spatial_nonneg r N))
    (by unfold factor; positivity)

theorem no_wilson {w : Data3} (hw : ThreeDerivatives w) (hr : RealData w)
    {c δ s T : ℝ} {N : ℕ} (h : CFL c N δ) (hd : 0 < δ) (hs : |s| ≤ T)
    (m : ℝ) (q : Channel) :
    ‖viewed m 0 N w δ s q - solution hw.finite m s q‖ ≤
      interpolatedCost m 0 c T * (meshH N^2 + δ^2) * norm3 w := by
  simpa only [abs_zero,zero_mul,add_zero] using physical_time_order hw hr h hd hs m 0 q

end SeedCore.V5.B8Energy
