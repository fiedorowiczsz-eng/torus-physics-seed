import SeedCore.V5.Witness.TwistMaxwell
import SeedCore.V5.Witness.UniOutside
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

open SeedCore.V5.B1Restrict

variable {q C : ℝ}

theorem face_size (a : ℝ) (i j : Fin 3) (x : Pt) :
    flux (stripe a) i j x = 0 ∨ |flux (stripe a) i j x| = 2*|a| := by
  have hs : |side x| = 1 := by unfold side; cases band x <;> simp
  fin_cases i <;> fin_cases j <;> simp [flux,stripe]
  all_goals
    right
    first
    | rw [show -(a*side x) - a*side x = -(2*a*side x) by ring,abs_neg,abs_mul,hs,
        mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    | rw [show a*side x + a*side x = 2*a*side x by ring,abs_mul,hs,mul_one,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Orbit.face (s : Orbit (strength q C)) (t : ℝ) :
    flux (s.sample t).2.1 2 0 0 = 2 * (s.u t/q) := by
  rw [sample,field,side_zero,mul_one]

theorem Orbit.angle (s : Orbit (strength q C)) (hq : q ≠ 0) (t : ℝ) :
    q * flux (s.sample t).2.1 2 0 0 = 2*s.u t := by rw [s.face]; field_simp

theorem Orbit.branch (s : Orbit (strength q C)) (hq : q ≠ 0) (t : ℝ) :
    halfBranch q (s.sample t).2.1 ↔ |s.u t| ≤ pi/4 := by
  have he : |q * flux (s.sample t).2.1 2 0 0| = 2 * |s.u t| := by
    rw [s.angle hq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · intro h
    linarith [h 2 0 0]
  · intro h i j x
    rcases face_size (s.u t/q) i j x with hz | hn
    · simp [sample,hz]
      positivity
    · rw [abs_mul,s.face,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
      simp only [sample,abs_mul q,hn]
      linarith

end SeedCore.V5.Twist
