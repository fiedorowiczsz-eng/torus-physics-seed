import SeedCore.V5.FaceFlux.FaceBDefect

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
Drugi rząd w równaniu Gaussa bez założenia B = 0 lub [B,P] = 0.
Pochodna wkładu ściany zawiera zmianę holonomii i zmianę koloru.
Wykorzystując ortogonalność transportu i poprzeczność nawiasu do C
można dokładnie odróżnić zerowanie obu składników od kompensacji.
-/

def faceAcceleration (s : Side) (P : Mat2) (B C : Color) : Color :=
  match s with
  | .right => carry Pᴴ (C + bracket B C) - C
  | .left => C - carry P (C - bracket B C)

theorem right_defect_rate {P : ℝ → Mat2} {B : ℝ → Color} {t : ℝ} {C : Color}
    (hu : ∀ v, IsUnitaryMat (P v)) (hp : HasDerivAt P (linkSpeed (P t) C) t)
    (hb : HasDerivAt B (-C) t) :
    HasDerivAt (fun v => defect .right (P v) (B v))
      (faceAcceleration .right (P t) (B t) C) t := by
  apply color_deriv_iff.mpr
  simp only [defect_right_val (hu _)]
  have ha : HasDerivAt (fun v => (P v)ᴴ) (linkSpeed (P t) C)ᴴ t := hp.star
  have hm := color_deriv_iff.mp hb
  refine (hm.sub ((ha.mul hm).mul hp)).congr_deriv ?_
  rw [faceAcceleration,Submodule.coe_sub,carry_val (isUnitaryMat_conjTranspose (hu t)),
    conjTranspose_conjTranspose,Submodule.coe_add]
  rw [linkSpeed,conjTranspose_smul,conjTranspose_mul,herm,star_neg,Complex.star_def,
    Complex.conj_I,neg_neg]
  simp only [Pi.mul_apply,Submodule.coe_neg,bracket,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,smul_sub,neg_smul]
  abel

theorem left_defect_rate {P : ℝ → Mat2} {B : ℝ → Color} {t : ℝ} {C : Color}
    (hu : ∀ v, IsUnitaryMat (P v))
    (hp : HasDerivAt P ((-Complex.I) • (P t * C.val)) t)
    (hb : HasDerivAt B (-C) t) :
    HasDerivAt (fun v => defect .left (P v) (B v))
      (faceAcceleration .left (P t) (B t) C) t := by
  apply color_deriv_iff.mpr
  simp only [defect_left_val (hu _)]
  have ha : HasDerivAt (fun v => (P v)ᴴ) ((-Complex.I) • (P t * C.val))ᴴ t := hp.star
  have hm := color_deriv_iff.mp hb
  refine (((hp.mul hm).mul ha).sub hm).congr_deriv ?_
  rw [faceAcceleration,Submodule.coe_sub,carry_val (hu t),Submodule.coe_sub]
  rw [conjTranspose_smul,conjTranspose_mul,herm,star_neg,Complex.star_def,Complex.conj_I,neg_neg]
  simp only [Pi.mul_apply,Submodule.coe_neg,bracket,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,smul_sub,neg_smul]
  abel

theorem carry_length {P : Mat2} (hu : IsUnitaryMat P) (K : Color) :
    trPair (carry P K).val (carry P K).val = trPair K.val K.val := by
  rw [carry_pair,carry_mul hu,hu.1,carry_one]

theorem faceAcceleration_zero_iff (s : Side) {P : Mat2} (hu : IsUnitaryMat P) (B C : Color) :
    faceAcceleration s P B C = 0 ↔ defect s P C = 0 ∧ bracket B C = 0 := by
  have h : faceAcceleration s P B C = 0 → bracket B C = 0 := by
    intro he
    by_contra hn
    have hpos := trPair_pos hn
    have h₁ := bracket_self_pair B C
    have h₂ := (trPair_comm C.val (bracket B C).val).trans h₁
    cases s with
    | right =>
      have hq := carry_length (isUnitaryMat_conjTranspose hu) (C + bracket B C)
      rw [sub_eq_zero.mp he,Submodule.coe_add,trPair_add_left,trPair_add,trPair_add,h₁,h₂] at hq
      linarith
    | left =>
      have hq := carry_length hu (C - bracket B C)
      rw [(sub_eq_zero.mp he).symm,Submodule.coe_sub,trPair_sub_left,trPair_sub,trPair_sub,h₁,h₂] at hq
      linarith
  constructor
  · intro he
    refine ⟨?_,h he⟩
    cases s <;> simp only [faceAcceleration,h he,add_zero,sub_zero,sub_eq_zero] at he
    · exact (defect_right P C).trans (sub_eq_zero.mpr he.symm)
    · exact (defect_left P C).trans (sub_eq_zero.mpr he.symm)
  · rintro ⟨he,hb⟩
    cases s with
    | right =>
      rw [defect_right,sub_eq_zero] at he
      rw [faceAcceleration,hb,add_zero,← he,sub_self]
    | left =>
      rw [defect_left,sub_eq_zero] at he
      rw [faceAcceleration,hb,sub_zero,he,sub_self]

theorem faceAcceleration_flat (s : Side) (C : Color) : faceAcceleration s 1 0 C = 0 := by
  refine (faceAcceleration_zero_iff s (by simp [IsUnitaryMat]) _ _).mpr ⟨defect_one s C,?_⟩
  apply Subtype.ext
  simp [bracket]

end SeedCore.V5.FaceB
