import SeedCore.V5.FaceFlux.JacBModel
import SeedCore.V5.FaceFlux.JacBCounterterm
import SeedCore.V5.FaceFlux.FaceBResult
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

namespace SeedCore.V5.Geometry

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ} {a b : Fin 3}

def side : FaceB.Side → JacB.Side
  | .right => .rightMC
  | .left => .leftMC

variable {s : Phase n}

/-- Recovery of the left/right infinitesimal rotations in the
independently implemented Hamiltonian and Jacobi calculations. -/
theorem curve_curl (r : FaceB.Side) {U : ℝ → Links n} {E : Electric n} {t : ℝ}
    (hu : ∀ a x, IsUnitaryMat (U t a x))
    (hd : ∀ a x, HasDerivAt (fun v => U v a x) (linkSpeed (U t a x) (E a x)) t)
    (a : Fin 3) (x : Sites n) :
    JacB.mc (side r) (plaquette (U t) a (a+1) x) (JacB.loopVelocity (U t) E a x) =
      (FaceB.curl r (U t) E a x).val := by
  have hp := plaquette_unitary hu a (a+1) x
  have hj := JacB.loop_rate hd a x
  cases r
  · have hf := FaceB.plaquette_right_rate hu hd a (a+1) x
    rw [hj.unique hf,side,JacB.mc,linkSpeed,Matrix.smul_mul,Matrix.mul_assoc,hp.2,
      Matrix.mul_one,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
    rfl
  · have hf := FaceB.plaquette_left_rate hu hd a (a+1) x
    rw [hj.unique hf,side,JacB.mc,Matrix.mul_smul,← Matrix.mul_assoc,hp.1,
      Matrix.one_mul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
    rfl

theorem same_curl (r : FaceB.Side) (hs : Physical s) (E : Electric n) :
    JacB.curl (side r) hs E = FaceB.curl r s.1.1 E := by
  choose Γ he hu hd using fun d y => link_curve (hs d y) (E d y)
  let U : ℝ → Links n := fun t d y => Γ d y t
  have h0 : U 0 = s.1.1 := funext fun d => funext (he d)
  have hv (d : Fin 3) (y : Sites n) :
      HasDerivAt (fun t => U t d y) (linkSpeed (U 0 d y) (E d y)) 0 := by
    rw [h0]
    exact hd d y
  funext a x
  apply Subtype.ext
  rw [JacB.curl_val]
  have hw := curve_curl r (U := U) (t := 0)
    (fun d y => adjoint_unitary (hu d y 0)) hv a x
  rw [h0] at hw
  exact hw

theorem same_force (r : FaceB.Side) (hs : Physical s) (B : FaceB.Faces n) :
    JacB.faceForce (side r) (-1) hs B = (FaceB.curlAdj r s.1.1 B,0) := by
  apply metric_ext
  intro p
  rw [JacB.faceForce_pair,neg_neg,one_mul,same_curl,FaceB.metric_pairing,
    FaceB.adjoint_pair,JacB.facePair,FaceB.metric_pairing]

theorem same_energy (c : Couplings) (s : Phase n) (B : FaceB.Faces n) :
    JacB.total c s B = FaceB.total c (s,B) := by
  rw [JacB.total_eq,FaceB.total_eq]
  rfl

end SeedCore.V5.Geometry
