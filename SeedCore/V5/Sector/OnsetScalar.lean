import SeedCore.V5.Sector.OnsetJet
import SeedCore.V5.Sector.RadialUData
import SeedCore.V5.Witness.LightUGrid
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

open SeedCore.V5.LightU SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {f g : ℝ → ℝ} {a : ℝ} {k : ℕ}

theorem Jet.weaken (h : Jet f (k+2) a) : Jet f k 0 := by
  have ha := (show ContinuousAt (fun t : ℝ => t^2) 0 from by fun_prop).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  unfold Jet at *
  have hl := h.mul ha
  norm_num only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp only [pow_add]
  field_simp

theorem Jet.compound (h : Jet f k 0) (hg : ContinuousAt g 0) :
    Jet (fun t => f t * g t) k 0 := by
  simpa only [zero_mul] using h.multiply hg

theorem Jet.restoring {c : Couplings} (hv : vacuum c)
    (h : Jet (fun t => f t - 1) k 0) (hf : ContinuousAt f 0) :
    Jet (fun t => RadialU.slope c (f t)) k 0 := by
  have hh := h.compound (g := fun t => 4*c.lam*(f t+1)*f t) (by fun_prop)
  refine hh.congr fun t => ?_
  rcases hv with hv|hv
  · simp [RadialU.slope,hv]
  · rw [RadialU.slope,hv]
    ring

theorem Jet.laplacian {φ : ℝ → Plane}
    (h : ∀ x, Jet (fun t => φ t x - 1) k 0) (x : Site) :
    Jet (fun t => lap (φ t) x) k 0 := by
  have hd (y : Site) : Jet (fun t => φ t y - φ t x) k 0 := by
    simpa only [sub_sub_sub_cancel_right,sub_zero] using (h y).sub (h x)
  have he (j : Fin 3) : Jet (fun t => φ t (after j x) - φ t x +
      (φ t (before j x) - φ t x)) k 0 := by
    simpa only [add_zero] using (hd (after j x)).add (hd (before j x))
  simpa only [lap,Fin.sum_univ_three,add_zero] using ((he 0).add (he 1)).add (he 2)

/-- The delay in the acceleration contributes exactly two integrations,
with no differentiability assumption above the displayed orders. -/
theorem Jet.second {v : ℝ → ℝ} (h : Jet g k a)
    (h₁ : ∀ t, HasDerivAt f (v t) t) (h₂ : ∀ t, HasDerivAt v (g t) t)
    (hv : v 0 = 0) (hf : f 0 = 1) :
    Jet (fun t => f t - 1) (k+2) (a / (k+1 : ℕ) / (k+2 : ℕ)) :=
  (h.integrate h₂ hv).integrate (fun t => (h₁ t).sub_const 1) (by simp [hf])

end SeedCore.V5.Onset
