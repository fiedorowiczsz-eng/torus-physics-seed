import SeedCore.V5.Green.B8Timed
import SeedCore.V5.Green.B8Slow
import SeedCore.V5.Green.B8Longitudinal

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

local instance measure_B8Energy_tests : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Energy_tests : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


namespace Tests

def dc : Data3 := fun k => if k = 0 then (0,(0,1)) else 0

theorem dc_constraints : RealData dc ∧ Transverse dc := by
  constructor
  · intro k
    by_cases h : k = 0 <;> simp [dc,h]
    apply Prod.ext <;> funext i <;> simp
  · intro k
    by_cases h : k = 0 <;> simp [dc,h,longitudinal,freq]

theorem dc_energy : ThreeDerivatives dc := by
  apply summable_of_ne_finset_zero (s := {0})
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [weight3,raw,dc,hk,observe,transport_apply]

theorem dc_gauss (m r t : ℝ) (N n : ℕ) (bg : X N → ℝ) :
    let a := scheme m r N dc t n
    gaussDW 0 bg a.1 a.2.2 = 0 := gauss dc_constraints.2 _ _ _ _ _ _

theorem dc_recovered (m r t : ℝ) (N n : ℕ) (a : Fin 3) :
    let y := recover N (scheme m r N dc t n) 0
    y.2.1 a = -((n:ℂ)*t) ∧ y.2.2.1 a = 1 ∧ y.2.2.2 a = 0 := by
  have hm : (0 : K) ∈ band N := by simp [band,B8Green.mem_box]
  have hev : average N 0 (dc 0).2 = (0,1) := by
    apply Prod.ext <;> funext i <;> simp [average,weight,angle,freq,face,edge,dc]
  have hp : sim N 0 = 0 := by funext i; simp [sim,angle,freq]
  have h0 (v : Pol) : curlSq 0 v = 0 := by funext i; simp [curlSq]
  have he := affine_kernel 0 ((0,1) : EM) (h0 _) (h0 _) t n
  dsimp only
  rw [recovery dc_constraints.1,approx,ite_eq_left hm]
  simp [gridAt,observe,gridState,hev,hp,he,transport_apply,rotor_apply,Complex.real_smul]

theorem half_cfl (N : ℕ) : CFL (1/2) N (meshH N / 2) := by
  exact ⟨by norm_num,by norm_num,by rw [abs_of_pos (half_pos (hpos _))]; linarith⟩

theorem endpoint_dc (m : ℝ) (N : ℕ) (q : Channel) :
    ‖viewed m 0 N dc (meshH N/2) (-1) q - solution dc_energy.finite m (-1) q‖ ≤
      interpolatedCost m 0 (1/2) 1 * (meshH N^2 + (meshH N/2)^2) * norm3 dc :=
  no_wilson dc_energy dc_constraints.1 (half_cfl N) (half_pos (hpos _)) (by norm_num) m q

theorem slower_than_sqrt :
    ∃ w : Data3, ∃ hw : FiniteEnergy w, RealData w ∧ Transverse w ∧ ¬ FinitePower 1 w ∧
      ∀ C : ℝ, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ (m r t : ℝ) (n : ℕ),
        ∃ q, C * Real.sqrt (meshH N) <
          ‖interpolant N (scheme m r N w t n) q - solution hw m (n*t) q‖ := by
  have he := hlim.sqrt
  rw [Real.sqrt_zero] at he
  obtain ⟨w,hw,ha,ht,hn,h⟩ := no_rate _ he
  refine ⟨w,hw,ha,ht,hn,fun C n₀ => ?_⟩
  obtain ⟨N,hN,hq⟩ := h C n₀
  refine ⟨N,hN,fun m r t n => ?_⟩
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hq (scheme m r N w t n) m (n*t)

end Tests
end SeedCore.V5.B8Energy
