import SeedCore.V5.Green.B8CornerDynamics
import SeedCore.V5.Green.B8CornerScale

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

theorem projected_packet (N : ℕ) (s : ℝ) :
    average N (corner N) (packet (peak N) s).2 =
    pair (attenuation N * (s / peak N)) 0 := by
  apply Prod.ext
  · funext i
    change weight N (corner N) i • (polar (s/peak N) i) = _
    rw [corner_weight]
    fin_cases i <;> simp [pair,polar,Complex.real_smul]
  · have hz : polar 0 = 0 := by funext i; fin_cases i <;> simp [polar]
    simp [pair,packet,hz,average]
    funext a
    simp [face]

variable {j N : ℕ} {t : ℝ}

theorem Sample.electric_gain (h : Sample j N t) :
    3*((j:ℝ)+1)/8 ≤ |electric (symbol N) t (attenuation N*(size j/peak N)) (count j)| := by
  have hh := h.initial_value
  have hp := size_pos j
  refine le_trans ?_ (electric_lower h.resonant h.times_symbol
    ((show 0 ≤ size j / 4 by positivity).trans hh))
  have hg := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (count j))
  linarith [count_size j]

theorem Sample.gain (h : Sample j N t) (m r : ℝ) :
    3*((j:ℝ)+1)/8 ≤ ‖component (.electric 0) (gridAt m r N (corner N)
      (packet (peak N) (size j)) t (count j))‖ := by
  have he : sim N (corner N) = diagonal (symbol N) := funext (corner_component N)
  refine h.electric_gain.trans ?_
  unfold gridAt gridState
  rw [projected_packet,he]
  exact Complex.abs_re_le_norm _

end EdgeCFL
end SeedCore.V5.B8Energy
