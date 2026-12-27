import SeedCore.V5.Witness.TwistGrid
import SeedCore.V5.Witness.TwistODE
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

theorem ph_add (s t : ℝ) :
    fourierPhase (s+t) = fourierPhase s * fourierPhase t := by
  simp only [fourierPhase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem ph_norm (s : ℝ) : ‖fourierPhase s‖ = 1 := by
  simp [fourierPhase,Complex.norm_exp]

theorem ph_cancel (s : ℝ) : star (fourierPhase s) * fourierPhase s = 1 := by
  rw [← phase_neg,← ph_add,neg_add_cancel]
  simp [fourierPhase]

theorem seam : fourierPhase pitch ^ 3 = 1 := by
  rw [pow_succ,sq,← ph_add,← ph_add]
  rw [show pitch + pitch + pitch = 2*pi by unfold pitch; ring]
  simp [fourierPhase,Complex.exp_two_pi_mul_I]

def winding (x : Pt) : ℂ := fourierPhase pitch ^ (x 2).val

theorem winding_next (x : Pt) : winding (after 2 x) = fourierPhase pitch * winding x := by
  have he (k : Fin (box 2)) : fourierPhase pitch ^ (k+1).val =
      fourierPhase pitch * fourierPhase pitch ^ k.val := by
    change Fin 3 at k
    fin_cases k
    · change _ ^ 1 = _ * _ ^ 0
      ring
    · change _ ^ 2 = _ * _ ^ 1
      ring
    · change _ ^ 0 = _ * _ ^ 2
      rw [pow_zero,← pow_succ',seam]
  simpa only [winding,after,Function.update_self] using he (x 2)

theorem winding_prev (x : Pt) :
    winding (before 2 x) = star (fourierPhase pitch) * winding x := by
  have h := winding_next (before 2 x)
  rw [after_before] at h
  rw [h,← mul_assoc,ph_cancel,one_mul]

@[simp] theorem winding_norm (x : Pt) : ‖winding x‖ = 1 := by
  simp [winding,norm_pow,ph_norm]

@[simp] theorem winding_x (x : Pt) : winding (after 0 x) = winding x := by
  simp [winding,after]
@[simp] theorem winding_x' (x : Pt) : winding (before 0 x) = winding x := by
  simp [winding,before]
@[simp] theorem winding_y (x : Pt) : winding (after 1 x) = winding x := by
  simp [winding,after]
@[simp] theorem winding_y' (x : Pt) : winding (before 1 x) = winding x := by
  simp [winding,before]

end SeedCore.V5.Twist
