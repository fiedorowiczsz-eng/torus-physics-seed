import SeedCore.V5.Witness.TwistTime
import SeedCore.V5.Witness.TwistEnergy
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

def initial (C : ℝ) : State2 box :=
  ((particle false C,particle true C),0,0)

variable {q C : ℝ}

def Orbit.sample (s : Orbit (strength q C)) (t : ℝ) : State2 box :=
  ((particle false (amplitude s C t),particle true (amplitude s C t)),
    stripe (s.u t/q),stripe (-(s.v t/q)))

theorem Orbit.initial (s : Orbit (strength q C)) : s.sample 0 = Twist.initial C := by
  simp [sample,Twist.initial,s.flat,s.rest,amplitude,s.phase,rot]

theorem Orbit.neutral (s : Orbit (strength q C)) (t : ℝ) :
    twoSpeciesGauss q (s.sample t).1.1 (s.sample t).1.2 (s.sample t).2.2 = 0 := by
  funext x
  simp [twoSpeciesGauss,sample,div_zero,density]

theorem Orbit.maxwell (s : Orbit (strength q C)) (hq : q ≠ 0) :
    DiracMaxwellTwoSpecies 0 0 q (fun t => (s.sample t).1.1) (fun t => (s.sample t).1.2)
      (fun t => (s.sample t).2.1) (fun t => (s.sample t).2.2) := by
  refine ⟨s.components hq false C,s.components hq true C,?_,?_⟩
  · intro t j x
    by_cases hj : j = 2
    · simp only [sample,stripe,hj,ite_true,neg_mul,neg_neg]
      exact ((s.speed t).div_const q).mul_const (side x)
    · simp only [sample,stripe,hj,ite_false,neg_zero]
      exact hasDerivAt_const _ _
  · intro t j x
    simp only [sample,magnet,current hq,modulus,stripe]
    by_cases hj : j = 2
    · simp only [hj,ite_true]
      refine (((s.force t).div_const q).neg.mul_const (side x)).congr_deriv ?_
      unfold push strength
      field_simp
      ring
    · simp only [hj,ite_false,mul_zero,sub_zero]
      exact hasDerivAt_const _ _

theorem Orbit.initial_current (s : Orbit (strength q C)) (hq : q ≠ 0) :
    q • twoSpeciesCurrent 0 q (s.sample 0).2.1 (s.sample 0).1.1 (s.sample 0).1.2 =
      stripe (q * C^2) := by
  simp only [sample,current hq,modulus,s.flat,add_zero,cos_pitch]
  funext j x
  by_cases hj : j = 2 <;> simp [stripe,hj]
  ring

end SeedCore.V5.Twist
