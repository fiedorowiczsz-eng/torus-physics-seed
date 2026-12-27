import SeedCore.V5.Unification.UniNoether
import SeedCore.V5.Unification.UniGauge
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open Filter Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem limit_mul {t : ℝ} {M : ℝ → X →L[ℝ] X} {v : ℝ → X} {w : X}
    (hM : ContinuousAt M t) (h : Tendsto v (𝓝[≠] t) (𝓝 w)) :
    Tendsto (fun u => M u (v u)) (𝓝[≠] t) (𝓝 (M t w)) := by
  have hc : Continuous (fun p : (X →L[ℝ] X) × X => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.continuousAt.tendsto.comp
    ((hM.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds h)

theorem variable_linear_zero {t : ℝ} {M : ℝ → X →L[ℝ] X} {v : ℝ → X} {w : X}
    (hM : ContinuousAt M t) (h : HasDerivAt v w t) (he : v t = 0) :
    HasDerivAt (fun u => M u (v u)) (M t w) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  change Tendsto (fun u => slope (fun r => M r (v r)) t u) _ _
  simpa only [slope_def_module,he,map_zero,sub_zero,map_smul] using limit_mul hM h.tendsto_slope

/-- An affine moving frame. Only its orbit through the instantaneous
state needs a derivative. Operator continuity controls the mixed term. -/
theorem derivative_in_frame {t : ℝ} {M N : ℝ → X →L[ℝ] X} {T : ℝ → X → X}
    (ha : ∀ u a b, T u a - T u b = M u (a-b))
    (hi : ∀ u v, N u (M u v) = v)
    (hM : ContinuousAt M t) (hN : ContinuousAt N t)
    {z : ℝ → X} {V : X} (hT : HasDerivAt (fun u => T u (z t)) V t) (w : X) :
    HasDerivAt (fun u => T u (z u)) (M t w + V) t ↔ HasDerivAt z w t := by
  constructor
  · intro h
    have hh := variable_linear_zero hN (h.sub hT) (sub_self _)
    have he (u : ℝ) : N u (T u (z u) - T u (z t)) = z u - z t := by rw [ha,hi]
    simpa only [Pi.sub_apply,he,add_sub_cancel_right,hi,sub_add_cancel] using hh.add_const (z t)
  · intro h
    have hh := variable_linear_zero hM (h.sub_const (z t)) (sub_self _)
    simpa only [Pi.add_def,← ha,sub_add_cancel] using hh.add hT

theorem shift_rate_at_zero {z : ℝ → X} {t : ℝ} {w : X} :
    HasDerivAt (fun u => z (t + u)) w 0 ↔ HasDerivAt z w t := by
  simp only [hasDerivAt_iff_tendsto_slope_zero,zero_add,add_zero]

end SeedCore.V5.Product
