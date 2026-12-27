import SeedCore.V5.FaceFlux.FaceBGauge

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
Błąd Gaussa będzie sumą w wierzchołku, a nie listą niezależnych
warunków na ściany. Dla każdej pojedynczej ściany dokładnie określamy
jego związek z komutatorem, łącznie z położeniem czynnika unitarnego.
-/

def defect (s : Side) (P : Mat2) (B : Color) : Color :=
  carry (firstFrame s P)ᴴ B - carry (secondFrame s P)ᴴ B

theorem defect_right (P : Mat2) (B : Color) :
    defect .right P B = B - carry Pᴴ B := by
  simp only [defect,firstFrame,secondFrame,conjTranspose_one,carry_one]

theorem defect_left (P : Mat2) (B : Color) :
    defect .left P B = carry P B - B := by
  simp only [defect,firstFrame,secondFrame,conjTranspose_one,conjTranspose_conjTranspose,carry_one]

theorem defect_right_val {P : Mat2} (hp : IsUnitaryMat P) (B : Color) :
    (defect .right P B).val = B.val - Pᴴ * B.val * P := by
  rw [defect_right,Submodule.coe_sub,carry_val (isUnitaryMat_conjTranspose hp),
    conjTranspose_conjTranspose]

theorem defect_left_val {P : Mat2} (hp : IsUnitaryMat P) (B : Color) :
    (defect .left P B).val = P * B.val * Pᴴ - B.val := by
  rw [defect_left,Submodule.coe_sub,carry_val hp]

theorem defect_commutator {P : Mat2} (hp : IsUnitaryMat P) (B : Color) :
    P * (defect .right P B).val = P * B.val - B.val * P ∧
    (defect .left P B).val * P = P * B.val - B.val * P := by
  rw [defect_right_val hp,defect_left_val hp,Matrix.mul_sub,Matrix.sub_mul,
    ← Matrix.mul_assoc P (Pᴴ * B.val),← Matrix.mul_assoc P Pᴴ,hp.2,Matrix.one_mul,
    Matrix.mul_assoc _ Pᴴ P,hp.1,Matrix.mul_one]
  exact ⟨rfl,rfl⟩

theorem defect_zero_iff (s : Side) {P : Mat2} (hp : IsUnitaryMat P) (B : Color) :
    defect s P B = 0 ↔ B.val * P = P * B.val := by
  constructor
  · intro h
    obtain ⟨hr,hl⟩ := defect_commutator hp B
    cases s with
    | right =>
      rw [h,Submodule.coe_zero,Matrix.mul_zero] at hr
      exact (sub_eq_zero.mp hr.symm).symm
    | left =>
      rw [h,Submodule.coe_zero,Matrix.zero_mul] at hl
      exact (sub_eq_zero.mp hl.symm).symm
  · intro h
    apply Subtype.ext
    cases s with
    | right =>
      rw [defect_right_val hp,Matrix.mul_assoc,h,cancel_dagger hp,sub_self,Submodule.coe_zero]
    | left =>
      rw [defect_left_val hp,← h,Matrix.mul_assoc,hp.2,Matrix.mul_one,sub_self,Submodule.coe_zero]

theorem defect_ne_iff (s : Side) {P : Mat2} (hp : IsUnitaryMat P) (B : Color) :
    defect s P B ≠ 0 ↔ B.val * P - P * B.val ≠ 0 := by
  rw [Ne,Ne,defect_zero_iff s hp,sub_eq_zero]

theorem defect_gauge (s : Side) {G : Mat2} (hg : IsUnitaryMat G) (P : Mat2) (B : Color) :
    defect s (G * P * Gᴴ) (adjMap hg B) = adjMap hg (defect s P B) := by
  cases s with
  | right => rw [defect_right,defect_right,conjugate_dagger,carry_gauge hg hg,map_sub]
  | left => rw [defect_left,defect_left,carry_gauge hg hg,map_sub]

theorem defect_zero (s : Side) (P : Mat2) : defect s P 0 = 0 := by
  rw [defect,map_zero,map_zero,sub_zero]

theorem defect_neg (s : Side) (P : Mat2) (B : Color) :
    defect s P (-B) = -defect s P B := by
  rw [defect,defect,map_neg,map_neg,neg_sub_neg,neg_sub]

theorem defect_one (s : Side) (B : Color) : defect s 1 B = 0 := by
  cases s <;> simp only [defect_right,defect_left,conjTranspose_one,carry_one,sub_self]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def source (s : Side) (U : Links n) (B : Faces n) (x : Sites n) : Color :=
  ∑ a, defect s (plaquette U a (a+1) x) (B a x)

theorem source_gauge (s : Side) (g : Gauge n) (U : Links n) (B : Faces n) (x : Sites n) :
    source s (nonAbelianGaugeTransform g.val U) (act g B) x =
      adjMap (g.unitary x) (source s U B x) := by
  simp only [source,act_apply,plaquette_gauge_covariant g.val g.unitary,defect_gauge,map_sum]

theorem source_single (s : Side) (U : Links n) (B : Faces n) (x : Sites n)
    (a : Fin 3) (h : ∀ b, b ≠ a → B b x = 0) :
    source s U B x = defect s (plaquette U a (a+1) x) (B a x) := by
  rw [source,Finset.sum_eq_single a]
  · intro b _ hb
    rw [h b hb,defect_zero]
  · simp

theorem source_single_iff (s : Side) {U : Links n} (hu : ∀ a x, IsUnitaryMat (U a x))
    (B : Faces n) (x : Sites n) (a : Fin 3) (h : ∀ b, b ≠ a → B b x = 0) :
    source s U B x ≠ 0 ↔
      (B a x).val * plaquette U a (a+1) x - plaquette U a (a+1) x * (B a x).val ≠ 0 := by
  rw [source_single s U B x a h,defect_ne_iff s (plaquette_unitary hu a (a+1) x)]

theorem source_right (U : Links n) (hu : ∀ a x, IsUnitaryMat (U a x))
    (B : Faces n) (x : Sites n) :
    (source .right U B x).val = ∑ a, ((B a x).val -
      (plaquette U a (a+1) x)ᴴ * (B a x).val * plaquette U a (a+1) x) := by
  simp only [source,Submodule.coe_sum,defect_right_val (plaquette_unitary hu _ _ _)]

theorem source_left (U : Links n) (hu : ∀ a x, IsUnitaryMat (U a x))
    (B : Faces n) (x : Sites n) :
    (source .left U B x).val = ∑ a, (plaquette U a (a+1) x * (B a x).val *
      (plaquette U a (a+1) x)ᴴ - (B a x).val) := by
  simp only [source,Submodule.coe_sum,defect_left_val (plaquette_unitary hu _ _ _)]

end SeedCore.V5.FaceB
