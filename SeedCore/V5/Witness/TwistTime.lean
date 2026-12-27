import SeedCore.V5.Witness.TwistSpectrum
import SeedCore.V5.Witness.TwistCurrent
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

def strength (q C : ℝ) := 2*q^2*C^2

theorem strength_pos {q C : ℝ} (hq : q ≠ 0) (hC : 0 < C) : 0 < strength q C := by
  unfold strength
  positivity

variable {K : ℝ}

def amplitude (s : Orbit K) (C t : ℝ) := (C : ℂ) * rot (s.clock t)

theorem modulus (s : Orbit K) (C t : ℝ) : ‖amplitude s C t‖^2 = C^2 := by
  have hn : ‖rot (s.clock t)‖ = 1 := by rw [← fourierPhase_eq,ph_norm]
  rw [amplitude,norm_mul,hn,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem Orbit.amplitude_rate (s : Orbit K) (C t : ℝ) :
    HasDerivAt (amplitude s C)
      ((-Complex.I * (Real.sin (pitch + s.u t) : ℂ)) * amplitude s C t) t := by
  unfold amplitude
  refine (((hasDerivAt_rot _).scomp t (s.rotation t)).const_mul (C:ℂ)).congr_deriv ?_
  rw [Complex.real_smul,Complex.ofReal_neg]
  ring

theorem Orbit.particle_rate (s : Orbit K) {q : ℝ} (hq : q ≠ 0)
    (b : Bool) (C t : ℝ) (x : Pt) :
    HasDerivAt (fun r => particle b (amplitude s C r) x)
      ((-Complex.I) • diracWilsonH 0 0 (charge q b) (stripe (s.u t/q))
        (particle b (amplitude s C t)) x) t := by
  rw [mode hq,smul_smul]
  simp only [particle,smul_smul]
  refine (((s.amplitude_rate C t).mul_const (turn (high b x) (winding x))).smul_const
    (unit (high b x))).congr_deriv ?_
  rw [mul_assoc]

theorem Orbit.components (s : Orbit K) {q : ℝ} (hq : q ≠ 0)
    (b : Bool) (C t : ℝ) (x : Pt) :
    let ψ (r : ℝ) := particle b (amplitude s C r)
    let e := diracWilsonH 0 0 (charge q b) (stripe (s.u t/q)) (ψ t) x
    HasDerivAt (fun r => (ψ r x).1.1) (-Complex.I * e.1.1) t ∧
    HasDerivAt (fun r => (ψ r x).1.2) (-Complex.I * e.1.2) t ∧
    HasDerivAt (fun r => (ψ r x).2.1) (-Complex.I * e.2.1) t ∧
    HasDerivAt (fun r => (ψ r x).2.2) (-Complex.I * e.2.2) t := by
  obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp (s.particle_rate hq b C t x)
  obtain ⟨hl₁,hl₂⟩ := (derivative_prod_iff _ _ _).mp hl
  obtain ⟨hr₁,hr₂⟩ := (derivative_prod_iff _ _ _).mp hr
  exact ⟨hl₁,hl₂,hr₁,hr₂⟩

end SeedCore.V5.Twist
