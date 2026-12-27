import SeedCore.V5.Witness.TwistODE
import SeedCore.V5.Sector.OnsetJet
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

def drop (x : ℝ) := Real.sin pitch - Real.sin (pitch + x)

theorem cos_pitch : Real.cos pitch = -(1/2) := by
  rw [show pitch = pi - pi/3 by unfold pitch; ring,Real.cos_pi_sub,Real.cos_pi_div_three]

theorem sin_pitch : Real.sin pitch = Real.sqrt 3 / 2 := by
  rw [show pitch = pi - pi/3 by unfold pitch; ring,Real.sin_pi_sub,Real.sin_pi_div_three]

theorem start_sine : 1/2 < Real.sin pitch := by
  rw [sin_pitch]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]

theorem drop_eq (x : ℝ) :
    drop x = Real.sin pitch * (1 - Real.cos x) + Real.sin x / 2 := by
  rw [drop,Real.sin_add,cos_pitch]
  ring

@[simp] theorem drop_pi : drop pi = 2 * Real.sin pitch := by
  rw [drop_eq,Real.cos_pi,Real.sin_pi]
  ring

variable {K : ℝ}

theorem Orbit.energy (s : Orbit K) (t : ℝ) :
    s.v t ^ 2 = 2*K * drop (s.u t) - 4 * (s.u t)^2 := by
  let e (x : ℝ) := (s.v x)^2 + 4*(s.u x)^2 + (2*K)*Real.sin (pitch+s.u x)
  have he (r : ℝ) : HasDerivAt e 0 r := by
    have h := (((s.force r).fun_pow 2).add (((s.speed r).fun_pow 2).const_mul 4)).add
      (((s.speed r).const_add pitch).sin.const_mul (2*K))
    convert h using 1
    unfold push
    norm_num
    ring
  have hc := fixed_on_line he t 0
  simp only [e,s.flat,s.rest,add_zero] at hc
  unfold drop
  nlinarith

theorem Orbit.start (s : Orbit K) : HasDerivAt s.v (K/2) 0 := by
  have h := s.force 0
  rw [s.flat,push,add_zero,cos_pitch,show -4 * (0 : ℝ) - K * -(1/2) = K/2 by ring] at h
  exact h

theorem Orbit.origin (s : Orbit K) : Onset.Jet s.u 2 (K/4) := by
  have h := (Onset.Jet.of_first s.start s.rest).integrate s.speed s.flat
  norm_num at h
  rwa [show K/4 = K/2/2 by ring]

theorem Orbit.launch (s : Orbit K) (hK : 0 < K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s.u t ∧ 0 < s.v t := by
  have h := (Onset.Jet.of_first s.start s.rest)
  have g := s.origin
  unfold Onset.Jet at *
  filter_upwards [((g.eventually (lt_mem_nhds (show 0 < K/4 by positivity))).filter_mono
    (nhdsGT_le_nhdsNE 0)), ((h.eventually (lt_mem_nhds (show 0 < K/2 by positivity))).filter_mono
    (nhdsGT_le_nhdsNE 0)), self_mem_nhdsWithin] with t hu hv ht
  have ht' : 0 < t := ht
  constructor
  · simpa only [zero_mul] using (lt_div_iff₀ (pow_pos ht' 2)).mp hu
  · simpa only [zero_mul] using (lt_div_iff₀ (pow_pos ht' 1)).mp hv

end SeedCore.V5.Twist
