import SeedCore.V5.FaceFlux.FaceBCurvature

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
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
Zmiana trywializacji. Ta sama ściana po przeniesieniu przez P† ma
identyczną moc, siłę i źródło Gaussa. Różniczkowanie przeniesienia
daje jednak dodatkowy wyraz z [B,C]. Współrzędne poruszają się wraz
z holonomią i dwie osobno przyjęte reguły Faradaya nie muszą przechodzić
w siebie na trajektorii.
-/

theorem reframe_defect {P : Mat2} (hp : IsUnitaryMat P) (B : Color) :
    defect .left P (carry Pᴴ B) = defect .right P B := by
  rw [defect_left,defect_right,carry_mul (isUnitaryMat_conjTranspose hp),hp.2,carry_one]

theorem reframe_rate {P : ℝ → Mat2} {B : ℝ → Color} {t : ℝ} {C : Color}
    (hu : ∀ v, IsUnitaryMat (P v)) (hp : HasDerivAt P (linkSpeed (P t) C) t)
    (hb : HasDerivAt B (-C) t) :
    HasDerivAt (fun v => carry (P v)ᴴ (B v))
      (-(carry (P t)ᴴ C) - carry (P t)ᴴ (bracket (B t) C)) t := by
  have hd := hb.sub (right_defect_rate hu hp hb)
  have he : B - (fun v => defect .right (P v) (B v)) = fun v => carry (P v)ᴴ (B v) := by
    funext v
    rw [Pi.sub_apply,defect_right,sub_sub_cancel]
  rw [he] at hd
  refine hd.congr_deriv ?_
  rw [faceAcceleration,map_add]
  abel

theorem reframe_faraday_iff {P : ℝ → Mat2} {B : ℝ → Color} {t : ℝ} {C : Color}
    (hu : ∀ v, IsUnitaryMat (P v)) (hp : HasDerivAt P (linkSpeed (P t) C) t)
    (hb : HasDerivAt B (-C) t) :
    HasDerivAt (fun v => carry (P v)ᴴ (B v)) (-(carry (P t)ᴴ C)) t ↔
      bracket (B t) C = 0 := by
  have hd := reframe_rate hu hp hb
  constructor
  · intro h
    have hz := congrArg (carry (P t)) (sub_eq_self.mp (hd.unique h))
    rw [carry_mul (isUnitaryMat_conjTranspose (hu t)),(hu t).2,carry_one,map_zero] at hz
    exact hz
  · intro h
    rwa [h,map_zero,sub_zero] at hd

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def reframe (U : Links n) (B : Faces n) : Faces n :=
  fun a x => carry (plaquette U a (a+1) x)ᴴ (B a x)

def reframeState (z : Extended n) : Extended n := (z.1,reframe z.1.1.1 z.2)

theorem reframe_force {U : Links n} (hu : ∀ a x, IsUnitaryMat (U a x)) (B : Faces n) :
    curlAdj .left U (reframe U B) = curlAdj .right U B := by
  have ha : pull (firstFrame .left) U (reframe U B) = pull (firstFrame .right) U B := by
    funext a x
    have hp := plaquette_unitary hu a (a+1) x
    simp only [pull,firstFrame,conjTranspose_conjTranspose,conjTranspose_one,carry_one,
      reframe,carry_mul (isUnitaryMat_conjTranspose hp),hp.2]
  have hb : pull (secondFrame .left) U (reframe U B) = pull (secondFrame .right) U B := by
    funext a x
    simp only [pull,secondFrame,conjTranspose_one,carry_one,reframe]
  rw [curlAdj,curlAdj,ha,hb]

theorem reframe_source {U : Links n} (hu : ∀ a x, IsUnitaryMat (U a x))
    (B : Faces n) (x : Sites n) : source .left U (reframe U B) x = source .right U B x := by
  exact Finset.sum_congr rfl fun a _ => reframe_defect (plaquette_unitary hu a (a+1) x) _

theorem reframe_energy (c : Couplings) (z : Extended n) (hu : Physical z.1) :
    total c (reframeState z) = total c z := by
  rw [total,total,reframeState,faceEnergy_eq,faceEnergy_eq]
  simp only [reframe,carry_length (isUnitaryMat_conjTranspose
    (plaquette_unitary hu.unitary _ _ _))]

theorem Solves.reframe_iff {c : Couplings} {z : ℝ → Extended n}
    (hd : Solves .right c z) (hu : Physical (z 0).1) :
    Solves .left c (fun t => reframeState (z t)) ↔
      ∀ t a x, bracket ((z t).2 a x) (curl .right (z t).1.1.1 (z t).1.2.1 a x) = 0 := by
  have he := (equations_iff .right c z).mpr hd
  have hf (t : ℝ) (a : Fin 3) (x : Sites n) :
      HasDerivAt (fun v => (reframeState (z v)).2 a x)
        ((drive .left c (reframeState (z t))).2 a x) t ↔
        bracket ((z t).2 a x) (curl .right (z t).1.1.1 (z t).1.2.1 a x) = 0 := by
    have hp (v : ℝ) := plaquette_unitary (hd.physical hu v).unitary a (a+1) x
    have hr := plaquette_right_rate (U := fun v => (z v).1.1.1)
      (hd.physical hu t).unitary (he.2 t).1 a (a+1) x
    change HasDerivAt _ (-faceCurl .left (z t).1.1.1 (z t).1.2.1 a (a+1) x) t ↔ _
    rw [faceCurl,rotation_change (hp t)]
    exact reframe_faraday_iff hp hr ((he.2 t).2.2.2.2 a x)
  constructor
  · intro h t a x
    exact (hf t a x).mp (hasDerivAt_pi.mp
      (hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp (h t)).2 a) x)
  · intro h t
    refine (derivative_prod_iff _ _ _).mpr ⟨?_,hasDerivAt_pi.mpr fun a =>
      hasDerivAt_pi.mpr fun x => (hf t a x).mpr (h t a x)⟩
    refine ((derivative_prod_iff _ _ _).mp (hd t)).1.congr_deriv ?_
    simp only [drive,reframeState,acceleration,reframe_force (hd.physical hu t).unitary]

end SeedCore.V5.FaceB
