import SeedCore.V5.Witness.TwistPhase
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

def high (b : Bool) (x : Pt) : Bool := band x == b
def charge (q : ℝ) (b : Bool) := if b then -q else q
def unit (h : Bool) : DiracSpinor :=
  if h then ((1,0),0) else (0,(1,0))
def turn (h : Bool) (z : ℂ) := if h then z else star z
def directional (h : Bool) (u : ℝ) := turn h (fourierPhase u)
def particle (b : Bool) (w : ℂ) (x : Pt) : DiracSpinor :=
  (w * turn (high b x) (winding x)) • unit (high b x)

theorem density (b : Bool) (w : ℂ) (x : Pt) :
    diracDensity (particle b w x) = ‖w‖ ^ 2 := by
  unfold particle
  cases high b x <;> simp [diracDensity,normSq,turn,unit]

theorem along_xy (b : Bool) (w : ℂ) (x : Pt) (a : Fin 3) (ha : a ≠ 2) :
    particle b w (after a x) = particle b w (before a x) := by
  fin_cases a <;> simp_all [particle,high,band_next,band_prev]

theorem turn_mul (h : Bool) (u v : ℂ) :
    turn h (u*v) = turn h u * turn h v := by
  cases h <;> simp [turn]

theorem turn_star (h : Bool) (u : ℂ) :
    turn h (star u) = star (turn h u) := by cases h <;> simp [turn]

theorem forward (b : Bool) (w : ℂ) (x : Pt) :
    particle b w (after 2 x) = directional (high b x) pitch • particle b w x := by
  simp only [particle,directional,high,band_z,winding_next,turn_mul,smul_smul]
  congr 1
  ring

theorem backward (b : Bool) (w : ℂ) (x : Pt) :
    particle b w (before 2 x) = star (directional (high b x) pitch) • particle b w x := by
  simp only [particle,directional,high,band_z',winding_prev,turn_mul,turn_star,smul_smul]
  congr 1
  ring

theorem phase_A {q : ℝ} (hq : q ≠ 0) (b : Bool) (u : ℝ) (x : Pt) :
    gridLink (charge q b) (stripe (u/q)) 2 x = star (directional (high b x) u) := by
  simp only [gridLink,stripe,ite_true,side,charge,high,directional]
  cases band x <;> cases b <;>
    simp [turn,show q * (u/q) = u by field_simp,phase_neg]

theorem hop_next {q : ℝ} (hq : q ≠ 0) (b : Bool) (u : ℝ) (w : ℂ) (x : Pt) :
    star (gridLink (charge q b) (stripe (u/q)) 2 x) • particle b w (after 2 x) =
    directional (high b x) (pitch+u) • particle b w x := by
  rw [forward,phase_A hq,star_star,smul_smul,mul_comm]
  simp only [directional,ph_add,turn_mul]

theorem hop_prev {q : ℝ} (hq : q ≠ 0) (b : Bool) (u : ℝ) (w : ℂ) (x : Pt) :
    gridLink (charge q b) (stripe (u/q)) 2 (before 2 x) • particle b w (before 2 x) =
    star (directional (high b x) (pitch+u)) • particle b w x := by
  rw [backward,phase_A hq,smul_smul]
  simp only [directional,ph_add,turn_mul,star_mul,high,band_z']

end SeedCore.V5.Twist
