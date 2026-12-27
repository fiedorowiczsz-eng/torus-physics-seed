import SeedCore.V5.LiePotential.LieAGrading
import SeedCore.V5.YangMills.B1RestrictAxial

/-!
# Dwie realizacje inwolucji spinowej

Dla m = r = gY = 0 wystarczy podział na lewą i prawą parę Weyla.
Gdy m + 3r = 0 na torusie o parzystych okresach, przemienny znak
kompensuje antykomutację skoku z macierzą chiralną. Drugi przypadek
dopuszcza dowolne r oraz gY. Nie zakłada niczego o łączach.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (hop_axial)

variable {n : Fin 3 → ℕ} {c : Couplings}

def weylMap : DiracSpinor →ₗ[ℂ] DiracSpinor where
  toFun p := (-p.1,p.2)
  map_add' p d := Prod.ext (neg_add p.1 d.1) rfl
  map_smul' z p := Prod.ext (smul_neg z p.1).symm rfl

theorem weyl_inner (p d : DiracSpinor) :
    diracInner (weylMap p) (weylMap d) = diracInner p d := by
  change pairInner (-p.1) (-d.1) + _ = _
  simp [pairInner, weylMap, diracInner]

theorem weyl_hop (s : ℝ) (a : Fin 3) (p : DiracSpinor) :
    weylMap (hop 0 s a p) = hop 0 s a (weylMap p) := by
  simp [weylMap, hop, pauli_neg]

def axialMap : DiracSpinor →ₗ[ℂ] DiracSpinor where
  toFun := axial
  map_add' p d := by simpa only [one_smul] using axial_linear 1 1 p d
  map_smul' z p := by
    simpa only [zero_smul, add_zero, RingHom.id_apply] using axial_linear z 0 p p

theorem axial_twice (p : DiracSpinor) : axial (axial p) = p := by
  simp only [axial, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

theorem axial_inner (p d : DiracSpinor) :
    diracInner (axial p) (axial d) = diracInner p d := by
  have h := axial_hermitian d (axial p)
  rw [axial_twice] at h
  rw [← h, diracInner, star_add, pairInner_conj, pairInner_conj]
  rfl

def paritySign (x : Sites n) : ℝ := (-1 : ℝ) ^ ((x 0).val + (x 1).val + (x 2).val)

theorem parity_square (x : Sites n) : paritySign x * paritySign x = 1 := by
  rw [paritySign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem parity_ne (x : Sites n) : paritySign x ≠ 0 := pow_ne_zero _ (by norm_num)

theorem parity_step {N : ℕ} [NeZero N] (he : Even N) (i : Fin N) :
    (-1 : ℝ) ^ (i + 1).val = -((-1 : ℝ) ^ i.val) := by
  have hi : (i+1).val = (i.val+1) % N := by simp [Fin.val_add, Nat.add_mod_mod]
  rw [hi]
  by_cases h : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt h, pow_succ, mul_neg_one]
  have hn : i.val + 1 = N := by omega
  rw [hn, Nat.mod_self, pow_zero]
  have hh : (-1 : ℝ) ^ N = 1 := he.neg_one_pow
  rw [← hn, pow_succ, mul_neg_one] at hh
  exact hh.symm

def staggerMap (x : Sites n) : DiracSpinor →ₗ[ℂ] DiracSpinor :=
  (paritySign x : ℂ) • axialMap

theorem stagger_apply (x : Sites n) (p : DiracSpinor) :
    staggerMap x p = (paritySign x : ℂ) • axial p := rfl

theorem stagger_twice (x : Sites n) (p : DiracSpinor) :
    staggerMap x (staggerMap x p) = p := by
  change (paritySign x : ℂ) • axialMap ((paritySign x : ℂ) • axialMap p) = p
  rw [map_smul, smul_smul, ← Complex.ofReal_mul, parity_square, Complex.ofReal_one, one_smul]
  exact axial_twice p

theorem stagger_inner (x : Sites n) (p d : DiracSpinor) :
    diracInner (staggerMap x p) (staggerMap x d) = diracInner p d := by
  have h (z : ℝ) (P D : DiracSpinor) :
      diracInner ((z : ℂ) • P) ((z : ℂ) • D) = ((z*z : ℝ) : ℂ) * diracInner P D := by
    simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_left,
      pairInner_smul_right, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [stagger_apply, stagger_apply, h, parity_square, Complex.ofReal_one, one_mul, axial_inner]

variable [∀ a, NeZero (n a)]

def weylGrading (hm : c.m = 0) (hr : c.r = 0) (hg : c.gY = 0) : Grading n c where
  op _ := weylMap
  square _ p := by change (- -p.1,p.2) = p; rw [neg_neg]
  isometry _ := weyl_inner
  mass := Or.inl (by rw [hm, hr, mul_zero, add_zero])
  yukawa := Or.inl hg
  ahead a _ p := by rw [hr]; exact weyl_hop _ a p
  behind a _ p := by rw [hr]; exact weyl_hop _ a p

theorem parity_after (he : ∀ a, Even (n a)) (a : Fin 3) (x : Sites n) :
    paritySign (after a x) = -paritySign x := by
  have step (i : Fin 3) (v : Fin (n i)) := parity_step (he i) v
  fin_cases a <;> simp [paritySign, after, pow_add, step]

theorem parity_before (he : ∀ a, Even (n a)) (a : Fin 3) (x : Sites n) :
    paritySign (before a x) = -paritySign x := by
  have h := parity_after he a (before a x)
  rw [after_before] at h
  linarith

omit [∀ a, NeZero (n a)] in
theorem stagger_hop {x y : Sites n} (h : paritySign y = -paritySign x)
    (r s : ℝ) (a : Fin 3) (p : DiracSpinor) :
    staggerMap x (hop r s a p) = hop r s a (staggerMap y p) := by
  have hl (z : ℂ) : hop r s a (z • axial p) = z • hop r s a (axial p) := by
    simpa only [zero_smul, add_zero] using hop_linear r s a z 0 (axial p) p
  rw [stagger_apply, stagger_apply, hop_axial, hl, h, Complex.ofReal_neg, neg_smul, smul_neg]

def staggered (he : ∀ a, Even (n a)) (hm : c.m + 3*c.r = 0) : Grading n c where
  op := staggerMap
  square := stagger_twice
  isometry := stagger_inner
  mass := Or.inl hm
  yukawa := Or.inr fun x p => (map_smul axialMap (paritySign x : ℂ) (axial p)).symm
  ahead a x := stagger_hop (parity_after he a x) _ _ a
  behind a x := stagger_hop (parity_before he a x) _ _ a

end SeedCore.V5.LieA
