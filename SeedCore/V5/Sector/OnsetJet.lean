import SeedCore.V5.Witness.UniPulse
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

end SeedCore.V5.Product

namespace SeedCore.V5.Onset

open SeedCore.V5.Product
open Filter Topology

/-! A coefficient at zero with the ordinary two-sided punctured limit.
These lemmas require only the derivatives used at each step. -/

def Jet (f : ℝ → ℝ) (k : ℕ) (u : ℝ) : Prop :=
  Tendsto (fun t => f t / t ^ k) (𝓝[≠] (0 : ℝ)) (𝓝 u)

namespace Jet

variable {f g : ℝ → ℝ} {a b : ℝ} {k l : ℕ}

theorem congr (h : Jet f k a) (he : ∀ t, f t = g t) : Jet g k a := funext he ▸ h

theorem of_continuous (h : ContinuousAt f 0) : Jet f 0 (f 0) := by
  simpa [Jet] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))

theorem of_first (h : HasDerivAt f a 0) (h₀ : f 0 = 0) : Jet f 1 a := by
  simpa only [Jet,pow_one,zero_add,h₀,sub_zero,smul_eq_mul,div_eq_inv_mul] using
    hasDerivAt_iff_tendsto_slope_zero.mp h

theorem add (h : Jet f k a) (h' : Jet g k b) : Jet (fun t => f t + g t) k (a+b) := by
  unfold Jet at *
  simpa only [add_div] using h.add h'

theorem sub (h : Jet f k a) (h' : Jet g k b) : Jet (fun t => f t - g t) k (a-b) := by
  unfold Jet at *
  simpa only [sub_div] using h.sub h'

theorem mul (h : Jet f k a) (h' : Jet g l b) : Jet (fun t => f t * g t) (k+l) (a*b) := by
  unfold Jet at *
  simpa only [pow_add,div_mul_div_comm] using h.mul h'

theorem scale (h : Jet f k a) (r : ℝ) : Jet (fun t => r * f t) k (r*a) := by
  unfold Jet at *
  simpa only [mul_div_assoc] using h.const_mul r

theorem multiply (h : Jet f k a) (hc : ContinuousAt g 0) :
    Jet (fun t => f t * g t) k (a * g 0) := by
  simpa only [Nat.add_zero] using h.mul (of_continuous hc)

theorem sin (h : Jet f k a) (hc : ContinuousAt f 0) (h₀ : f 0 = 0) :
    Jet (fun t => Real.sin (f t)) k a := by
  have hh : ContinuousAt (fun t => Real.sinc (f t)) 0 := Real.continuous_sinc.continuousAt.comp hc
  have he := h.multiply hh
  rw [h₀,Real.sinc_zero,mul_one] at he
  refine he.congr fun t => ?_
  by_cases hf : f t = 0
  · simp [hf]
  · rw [Real.sinc_of_ne_zero hf, mul_div_cancel₀ _ hf]

theorem integrate (h : Jet g k a) (hd : ∀ t, HasDerivAt f (g t) t) (h₀ : f 0 = 0) :
    Jet f (k+1) (a / (k+1 : ℕ)) := by
  have hh (t : ℝ) : HasDerivAt (fun s : ℝ => s^(k+1)) ((k+1 : ℕ) * t^k : ℝ) t := by
    simpa using (hasDerivAt_id' t).fun_pow (k+1)
  unfold Jet at *
  refine HasDerivAt.lhopital_zero_nhdsNE (g' := fun t => ((k+1 : ℕ) * t^k : ℝ)) (f' := g)
    (Eventually.of_forall hd) (Eventually.of_forall hh) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (show t ≠ 0 from ht))
  · simpa only [h₀] using (hd 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · simpa using (hh 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · exact (h.div_const (↑(k+1 : ℕ) : ℝ)).congr fun t => by
      simp only [div_eq_mul_inv,mul_inv]
      ring

end Jet

end SeedCore.V5.Onset
