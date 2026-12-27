import SeedCore.V5.Green.B8CriticalSamples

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

/-- High modes in the last retained diagonal have a non-negligible
edge-average multiplier even though their grid wavelength tends to two. -/
theorem corner_weight (N : ℕ) (a : Fin 3) : weight N (corner N) a = attenuation N := by
  unfold weight angle freq
  change Real.sinc (meshH N * (2*π*((↑(N/2:ℕ):ℤ):ℝ))/2) = _
  rw [Int.cast_natCast]
  rfl

theorem corner_component (N : ℕ) (a : Fin 3) : sim N (corner N) a = symbol N := by
  rw [sim_sinc]
  change freq (corner N) a * weight N (corner N) a = _
  rw [corner_weight,freq]
  change (2*π*((↑(N/2:ℕ):ℤ):ℝ)) * attenuation N = _
  rw [Int.cast_natCast]
  rfl

variable {j N : ℕ} {t : ℝ}

theorem Sample.times_symbol (b : Sample j N t) : 1 ≤ t * symbol N := by
  have hp := b.late
  unfold zeta at hp
  have h₁ : 0 < peak N := zero_lt_one.trans_le (peak_lower b.large)
  have h₂ : 0 < attenuation N := lt_trans (by norm_num) b.accurate
  have h₃ : 0 < t*symbol N := mul_pos b.positive (mul_pos h₁ h₂)
  nlinarith

theorem Sample.initial_value (b : Sample j N t) :
    size j / 4 ≤ symbol N * (attenuation N * (size j / peak N)) := by
  have hp := zero_lt_one.trans_le (peak_lower b.large)
  rw [show symbol N * (attenuation N * (size j / peak N)) =
    attenuation N^2 * size j by unfold symbol; field_simp]
  nlinarith [mul_le_mul_of_nonneg_right
    (show (1:ℝ)/4 ≤ attenuation N^2 by nlinarith [b.accurate]) (size_pos j).le]

theorem size_one (j : ℕ) : size j ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])

end EdgeCFL
end SeedCore.V5.B8Energy
