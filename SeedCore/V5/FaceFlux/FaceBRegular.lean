import SeedCore.V5.FaceFlux.FaceBAdjoint

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Regularność obu operatorów na całej liniowej przestrzeni pomocniczej.
Fizyczne rozwiązania pozostaną na SU(2) dzięki równaniu łączy.
-/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem first_smooth (s : Side) {P : X → Mat2} (h : ContDiff ℝ 1 P) :
    ContDiff ℝ 1 (fun t => firstFrame s (P t)) := by
  cases s
  · exact contDiff_const
  · exact daggerMap.contDiff.comp h

theorem second_smooth (s : Side) {P : X → Mat2} (h : ContDiff ℝ 1 P) :
    ContDiff ℝ 1 (fun t => secondFrame s (P t)) := by
  cases s
  · exact h
  · exact contDiff_const

variable {n : Fin 3 → ℕ} {U : X → Links n} {E : X → Electric n}

theorem link_smooth (hu : ContDiff ℝ 1 U) (a : Fin 3) (x : Sites n) :
    ContDiff ℝ 1 (fun t => U t a x) :=
  contDiff_pi.mp (contDiff_pi.mp hu a) x

theorem color_smooth (he : ContDiff ℝ 1 E) (a : Fin 3) (x : Sites n) :
    ContDiff ℝ 1 (fun t => E t a x) :=
  contDiff_pi.mp (contDiff_pi.mp he a) x

variable [∀ a, NeZero (n a)]

theorem loop_smooth (hu : ContDiff ℝ 1 U) (a b : Fin 3) (x : Sites n) :
    ContDiff ℝ 1 (fun t => plaquette (U t) a b x) :=
  (((link_smooth hu a x).mul (link_smooth hu b (after a x))).mul
    (daggerMap.contDiff.comp (link_smooth hu a (after b x)))).mul
    (daggerMap.contDiff.comp (link_smooth hu b x))

theorem arm_smooth (hu : ContDiff ℝ 1 U) (he : ContDiff ℝ 1 E) (a b : Fin 3) (x : Sites n) :
    ContDiff ℝ 1 (fun t => arm (U t) (E t) a b x) :=
  (color_smooth he a x).add (carry_smooth (link_smooth hu a x) (color_smooth he b (after a x)))

theorem curl_smooth (s : Side) (hu : ContDiff ℝ 1 U) (he : ContDiff ℝ 1 E) :
    ContDiff ℝ 1 (fun t => curl s (U t) (E t)) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
  have hp := loop_smooth hu a (a+1) x
  exact (carry_smooth (first_smooth s hp) (arm_smooth hu he a (a+1) x)).sub
    (carry_smooth (second_smooth s hp) (arm_smooth hu he (a+1) a x))

theorem pull_smooth {f : Mat2 → Mat2}
    (hf : ∀ {P : X → Mat2}, ContDiff ℝ 1 P → ContDiff ℝ 1 (fun t => f (P t)))
    (hu : ContDiff ℝ 1 U) (he : ContDiff ℝ 1 E) :
    ContDiff ℝ 1 (fun t => pull f (U t) (E t)) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
  exact carry_smooth (daggerMap.contDiff.comp (hf (loop_smooth hu a (a+1) x))) (color_smooth he a x)

theorem incoming_smooth (hu : ContDiff ℝ 1 U) (he : ContDiff ℝ 1 E)
    (b a : Fin 3) (x : Sites n) :
    ContDiff ℝ 1 (fun t => incoming (U t) (E t b) a x) :=
  carry_smooth (daggerMap.contDiff.comp (link_smooth hu a (before a x)))
    (color_smooth he b (before a x))

theorem curlAdj_smooth (s : Side) (hu : ContDiff ℝ 1 U) (he : ContDiff ℝ 1 E) :
    ContDiff ℝ 1 (fun t => curlAdj s (U t) (E t)) := by
  have hf := pull_smooth (f := firstFrame s) (first_smooth s) hu he
  have hg := pull_smooth (f := secondFrame s) (second_smooth s) hu he
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
  exact ((color_smooth hf a x).add (incoming_smooth hu hf (a-1) (a-1) x)).sub
    ((color_smooth hg (a-1) x).add (incoming_smooth hu hg a (a+1) x))

end SeedCore.V5.FaceB
