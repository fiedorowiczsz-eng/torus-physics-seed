import SeedCore.L5_EmbeddedJRMaxwell
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension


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

/-! Realizacja rzeczywistej algebry w konwencji SEED. Generatorem
antyhermitowskim odpowiadającym K jest iK. Norma energii jest unormowana
tak, że każda z macierzy Pauliego ma długość jeden. -/

/-- Rzeczywista przestrzeń bezśladowych macierzy hermitowskich. -/
def colorSpace : Submodule ℝ Mat2 where
  carrier := {A | IsSu2Alg A}
  zero_mem' := by simp [IsSu2Alg]
  add_mem' := by
    intro A B hA hB
    exact ⟨by rw [conjTranspose_add, hA.1, hB.1], by rw [trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' := by
    intro c A hA
    exact ⟨by rw [conjTranspose_smul, star_trivial, hA.1], by rw [trace_smul, hA.2, smul_zero]⟩

abbrev Color := ↥colorSpace

theorem herm (A : Color) : A.valᴴ = A.val := A.property.1
theorem traceless (A : Color) : trace A.val = 0 := A.property.2

/-- Blok Higgsa z v4 jest szczególnym dopuszczalnym polem. -/
def fromSeed (u : SeedPair) : Color :=
  ⟨blochHiggs u, blochHiggs_hermitian u, blochHiggs_traceless u⟩

/-- Iloczyn na generatorach, rozszerzony dwuliniowo na wszystkie macierze. -/
def trPair (A B : Mat2) : ℝ := (trace (A * B)).re / 2

theorem trPair_comm (A B : Mat2) : trPair A B = trPair B A := by
  unfold trPair
  rw [trace_mul_comm]

theorem trPair_add (A B C : Mat2) : trPair A (B + C) = trPair A B + trPair A C := by
  rw [trPair, Matrix.mul_add, trace_add, Complex.add_re, add_div]
  rfl

theorem trPair_sub (A B C : Mat2) : trPair A (B - C) = trPair A B - trPair A C := by
  rw [trPair, Matrix.mul_sub, trace_sub, Complex.sub_re, sub_div]
  rfl

theorem trPair_smul (A B : Mat2) (c : ℝ) : trPair A (c • B) = c * trPair A B := by
  simp only [trPair, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]

theorem trPair_add_left (A B C : Mat2) : trPair (A + B) C = trPair A C + trPair B C := by
  rw [trPair_comm, trPair_add, trPair_comm C A, trPair_comm C B]

theorem trPair_sub_left (A B C : Mat2) : trPair (A - B) C = trPair A C - trPair B C := by
  rw [trPair_comm, trPair_sub, trPair_comm C A, trPair_comm C B]

theorem trPair_smul_left (A B : Mat2) (c : ℝ) : trPair (c • A) B = c * trPair A B := by
  rw [trPair_comm, trPair_smul, trPair_comm B A]

theorem trPair_adjoint (A B U : Mat2) :
    trPair (U * A * Uᴴ) B = trPair A (Uᴴ * B * U) := by
  unfold trPair
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U, Matrix.mul_assoc A]

theorem trPair_conjugate {G : Mat2} (hg : IsUnitaryMat G) (A B : Mat2) :
    trPair (G * A * Gᴴ) (G * B * Gᴴ) = trPair A B := by
  rw [trPair_adjoint, Matrix.mul_assoc Gᴴ, Matrix.mul_assoc G, Matrix.mul_assoc G,
    Matrix.mul_assoc B, hg.1, Matrix.mul_one, ← Matrix.mul_assoc, hg.1, Matrix.one_mul]

theorem trPair_norm (A : Mat2) : trPair Aᴴ A = ‖A‖ ^ 2 / 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  unfold trPair Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Real.rpow_two]
  rw [Finset.sum_comm]

theorem trPair_color (A : Color) : trPair A.val A.val = ‖A‖ ^ 2 / 2 := by
  have h := trPair_norm A.val
  rw [herm] at h
  exact h

theorem trPair_nonneg (A : Color) : 0 ≤ trPair A.val A.val := by
  rw [trPair_color]
  positivity

theorem trPair_pos {A : Color} (h : A ≠ 0) : 0 < trPair A.val A.val := by
  rw [trPair_color]
  positivity

theorem unitary_norm_sq {A : Mat2} (h : IsUnitaryMat A) : ‖A‖ ^ 2 = 2 := by
  have ht := trPair_norm A
  simp only [trPair, h.1, Matrix.trace_fin_two, Matrix.one_apply_eq, Complex.add_re,
    Complex.one_re] at ht
  linarith

theorem adjoint_unitary {G : Mat2} (hG : IsSU2Mat G) : IsUnitaryMat G := ⟨hG.1, hG.2.1⟩

theorem su2_dagger {G : Mat2} (hG : IsSU2Mat G) : IsSU2Mat Gᴴ :=
  ⟨by rw [conjTranspose_conjTranspose, hG.2.1],
    by rw [conjTranspose_conjTranspose, hG.1],
    by rw [det_conjTranspose, hG.2.2, star_one]⟩

theorem su2_mul {G H : Mat2} (hG : IsSU2Mat G) (hH : IsSU2Mat H) : IsSU2Mat (G * H) := by
  have h := isUnitaryMat_mul (adjoint_unitary hG) (adjoint_unitary hH)
  exact ⟨h.1, h.2, by rw [det_mul, hG.2.2, hH.2.2, one_mul]⟩

/-- Adjoint z przestrzeni rzeczywistej do niej samej, również dla transportu z łącza. -/
def adj {G : Mat2} (hG : IsUnitaryMat G) (A : Color) : Color :=
  ⟨G * A.val * Gᴴ,
    by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, herm,
      Matrix.mul_assoc],
    by rw [trace_mul_cycle, hG.1, Matrix.one_mul, traceless]⟩

theorem adj_inverse {G : Mat2} (hG : IsUnitaryMat G) (A : Color) :
    adj (isUnitaryMat_conjTranspose hG) (adj hG A) = A := by
  apply Subtype.ext
  change Gᴴ * (G * A.val * Gᴴ) * Gᴴᴴ = _
  rw [conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc G, Matrix.mul_assoc G,
    Matrix.mul_assoc A.val,
    hG.1, Matrix.mul_one, ← Matrix.mul_assoc, hG.1, Matrix.one_mul]

/-- Nawias w konwencji hermitowskiej. -/
def bracket (A B : Color) : Color :=
  ⟨Complex.I • (A.val * B.val - B.val * A.val),
    by
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
        herm, herm, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub],
    by rw [trace_smul, trace_sub, trace_mul_comm, sub_self, smul_zero]⟩

theorem bracket_pair (A B C : Color) :
    trPair (bracket A B).val C.val = trPair A.val (bracket B C).val := by
  unfold bracket trPair
  dsimp only
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    trace_smul, trace_smul, trace_sub, trace_sub, Matrix.mul_assoc A.val,
    trace_mul_cycle B.val, trace_mul_comm (C.val * B.val)]

theorem bracket_self_pair (A B : Color) : trPair (bracket A B).val B.val = 0 := by
  rw [bracket_pair]
  simp [bracket, trPair]


end SeedCore.V5.B1YM
