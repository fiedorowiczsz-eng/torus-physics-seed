import SeedCore.V5.YangMills.B1YMCanonical

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Różniczkowanie w ramie trywializowanej. Sprawdzamy jawnie nawias
wektorów ramy i cykliczną tożsamość domknięcia formy kanonicznej.
W obliczeniu używamy wyłącznie pochodnych wzdłuż krzywych. -/

theorem bracket_jacobi (A B C : Color) :
    bracket (bracket A B) C + bracket (bracket B C) A + bracket (bracket C A) B = 0 := by
  apply Subtype.ext
  simp only [Submodule.coe_add,Submodule.coe_zero,bracket,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,smul_sub]
  abel

variable {n : Fin 3 → ℕ}

theorem frameBracket_jacobi (a b c : Mom n) :
    frameBracket (frameBracket a b) c + frameBracket (frameBracket b c) a +
      frameBracket (frameBracket c a) b = 0 := by
  apply Prod.ext
  · funext i x
    exact bracket_jacobi _ _ _
  · simp [frameBracket]

def movingBracket (X Y : Variation n) : Variation n := (frameBracket X.1 Y.1,0,0)

def frameRate (s : Phase n) (X Y : Variation n) : Phase n :=
  (((fun a x => linkSpeed (linkSpeed (s.1.1 a x) (X.1.1 a x)) (Y.1.1 a x)),0,0),0)

theorem frame_rate {z : ℝ → Phase n} {t : ℝ} {X : Variation n}
    (hd : HasDerivAt z (velocity (z t) X) t) (Y : Variation n) :
    HasDerivAt (fun u => velocity (z u) Y) (frameRate (z t) X Y) t := by
  simp only [velocity_apply] at hd ⊢
  have hw := ((derivative_prod_iff _ _ _).mp hd).1
  have hu := ((derivative_prod_iff _ _ _).mp hw).1
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_const _ _⟩
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_const _ _⟩
  refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ?_
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp hu a) x
  exact (h.const_mul (Y.1.1 a x).val).const_smul (-Complex.I)

theorem moving_bracket_eq (s : Phase n) (X Y : Variation n) :
    frameRate s X Y - frameRate s Y X = velocity s (movingBracket X Y) := by
  rw [velocity_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext a x
    exact link_frame_bracket _ _ _
  · simp [frameRate,movingBracket,frameBracket]
    rfl
  · simp [frameRate,movingBracket]

def omegaRate (X Y Z : Variation n) : ℝ :=
  metric X.2.2 (frameBracket Y.1 Z.1)

theorem omega_rate {z : ℝ → Phase n} {t : ℝ} {X : Variation n}
    (hd : HasDerivAt z (velocity (z t) X) t) (Y Z : Variation n) :
    HasDerivAt (fun u => omega (z u) Y Z) (omegaRate X Y Z) t := by
  have hp := ((derivative_prod_iff _ _ _).mp hd).2
  have he : HasDerivAt (fun u => metric (z u).2 (frameBracket Y.1 Z.1))
      (metric X.2.2 (frameBracket Y.1 Z.1)) t := by
    simp only [metric_comm _ (frameBracket Y.1 Z.1)]
    exact (metric (frameBracket Y.1 Z.1)).hasFDerivAt.comp_hasDerivAt t hp
  exact (he.const_add (metric Y.1 Z.2.2 - metric Y.2.2 Z.1)).add_const (spinArea Y.2.1 Z.2.1)

theorem omega_frame (s : Phase n) (X Y Z : Variation n) :
    omega s (movingBracket Y Z) X =
      omegaRate X Y Z + metric s.2 (frameBracket (frameBracket Y.1 Z.1) X.1) := by
  have hz : spinArea 0 X.2.1 = 0 := by rw [spinArea_skew,map_zero,neg_zero]
  simp [omega,omegaRate,movingBracket,hz,metric_comm (frameBracket Y.1 Z.1) X.2.2]

/-- Wzór Cartana na dω w ramie trzech dowolnych wektorów. -/
theorem omega_closed (s : Phase n) (X Y Z : Variation n) :
    omegaRate X Y Z + omegaRate Y Z X + omegaRate Z X Y -
      omega s (movingBracket X Y) Z - omega s (movingBracket Y Z) X -
      omega s (movingBracket Z X) Y = 0 := by
  have hj := congrArg (metric s.2) (frameBracket_jacobi X.1 Y.1 Z.1)
  rw [map_add,map_add,map_zero] at hj
  rw [omega_frame,omega_frame,omega_frame]
  linarith

end SeedCore.V5.B1YM
