import SeedCore.V5.Green.B8Approach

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

theorem fixed_margin (d : ℝ) (hd : 0 < d) :
    Margin (fun N => d * meshH N) ↔ 3*d^2 < 1 := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨N,hN⟩ := hc.exists
    have hu := hN.2.2
    rw [abs_of_pos (mul_pos hd (hpos _))] at hu
    have hh := le_of_mul_le_mul_right hu (hpos _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hd.le hN.1.le).mpr hh)
      (by norm_num)) hN.2.1
  · intro h
    exact ⟨d,Eventually.of_forall fun N => ⟨hd,h,(abs_of_pos (mul_pos hd (hpos N))).le⟩⟩

theorem fixed_limit (d : ℝ) : Tendsto (fun N => d * meshH N) atTop (𝓝 0) := by
  simpa using hlim.const_mul d

theorem fixed_positive (d : ℝ) (hd : 0 < d) :
    ∀ᶠ N in atTop, 0 < d * meshH N :=
  Eventually.of_forall fun N => mul_pos hd (hpos N)

/-- The endpoint is not admissible for the full input class,
even with the Nyquist boundary removed. -/
theorem critical_no_margin :
    ¬ Margin (fun N => (1/Real.sqrt 3) * meshH N) := by
  rw [fixed_margin _ (by positivity),div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

end EdgeCFL
end SeedCore.V5.B8Energy
