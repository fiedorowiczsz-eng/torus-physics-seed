import SeedCore.V5.Green.B8CourantCriterion
import SeedCore.V5.Green.B8CourantRatio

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

namespace Tests
theorem below (m r : ℝ) : Universal (fun N => 1/2 * meshH N) m r 1 :=
  stable ((fixed_margin _ (by norm_num : (0:ℝ) < 1/2)).mpr (by norm_num))
    (fixed_positive _ (by norm_num)) _ _ zero_le_one

theorem at_limit (m r : ℝ) : ¬ Universal (fun N => 1/Real.sqrt 3 * meshH N) m r 1 := by
  rw [sharp_CFL (fixed_limit _) (fixed_positive _ (by positivity)) _ _ one_pos]
  exact critical_no_margin

theorem no_safe_limit (m r : ℝ) {T : ℝ} (hT : 0 < T) :
    (∀ N, 0 < borderline N ∧ 3*(borderline N / meshH N)^2 < 1) ∧
      ¬ Universal borderline m r T :=
  ⟨borderline_inside,fun h => borderline_no_margin ((sharp_CFL borderline_tends
    (Eventually.of_forall fun N => (borderline_inside N).1) m r hT).mp h)⟩

theorem growing_window (n : ℕ) (hn : 0 < n) :
    ∃ z, z < 4 ∧ (n:ℝ)/2 ≤ response z n := by
  obtain ⟨z,_,hz,he⟩ := neighborhood n hn
  exact ⟨z,hz,he z le_rfl⟩

theorem constant_ratio (d : ℝ) (hd : 0 < d) (m r : ℝ) :
    Universal (fun N => d * meshH N) m r 2 ↔ d < 1 / Real.sqrt 3 := by
  rw [sharp_CFL (fixed_limit _) (fixed_positive _ hd) _ _ (by norm_num),fixed_margin d hd,
    ← sq_lt_sq₀ hd.le (by positivity),div_pow,Real.sq_sqrt (by norm_num)]
  constructor <;> intro hh <;> linarith

end Tests

end EdgeCFL
end SeedCore.V5.B8Energy
