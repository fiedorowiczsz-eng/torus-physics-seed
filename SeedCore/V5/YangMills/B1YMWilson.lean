import SeedCore.V5.YangMills.B1YMEnergy
import SeedCore.V5.YangMills.B1YMTransport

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

/-! Różniczka pojedynczej plakietki Wilsona. Każdy z czterech czynników
wnosi własny składnik, także wtedy, gdy wskutek okresowości dwa czynniki
zależą od tego samego łącza. -/

def twist (K : Color) (U : Mat2) : Mat2 := Complex.I • (K.val * U)

theorem twist_eq (K : Color) (U : Mat2) : twist K U = -linkSpeed U K := by
  rw [twist,linkSpeed,neg_smul,neg_neg]

theorem twist_conj (K : Color) (U : Mat2) :
    (twist K U)ᴴ = (-Complex.I) • (Uᴴ * K.val) := by
  rw [twist,conjTranspose_smul,conjTranspose_mul,herm,Complex.star_def,Complex.conj_I]

/-- Wkład w odpowiedź Wilsona od generatora w punkcie bazowym pętli. -/
def loopPair (P : Mat2) (K : Color) : ℝ := (trace (K.val * P)).im / 2

theorem loopPair_zero (P : Mat2) : loopPair P 0 = 0 := by simp [loopPair]

theorem loopPair_one (K : Color) : loopPair 1 K = 0 := by simp [loopPair,traceless]

def faceVariation (A B C D : Mat2) (K L M N : Color) : Mat2 :=
  Complex.I • (K.val * (A * B * Cᴴ * Dᴴ) + A * (L.val * (B * Cᴴ * Dᴴ)) -
    (A * B * Cᴴ) * (M.val * Dᴴ) - (A * B * Cᴴ * Dᴴ) * N.val)

def faceResponse (A B C D : Mat2) (K L M N : Color) : ℝ :=
  loopPair (A * B * Cᴴ * Dᴴ) K + loopPair (B * Cᴴ * Dᴴ * A) L -
    loopPair (Dᴴ * (A * B * Cᴴ)) M - loopPair (A * B * Cᴴ * Dᴴ) N

theorem face_matrix_rate {A B C D : ℝ → Mat2} {t : ℝ} {K L M N : Color}
    (ha : HasDerivAt A (twist K (A t)) t) (hb : HasDerivAt B (twist L (B t)) t)
    (hc : HasDerivAt C (twist M (C t)) t) (hd : HasDerivAt D (twist N (D t)) t) :
    HasDerivAt (fun u => A u * B u * (C u)ᴴ * (D u)ᴴ)
      (faceVariation (A t) (B t) (C t) (D t) K L M N) t := by
  have hc' : HasDerivAt (fun u => (C u)ᴴ) (twist M (C t))ᴴ t := hc.star
  have hd' : HasDerivAt (fun u => (D u)ᴴ) (twist N (D t))ᴴ t := hd.star
  refine (((ha.mul hb).mul hc').mul hd').congr_deriv ?_
  rw [twist_conj,twist_conj]
  simp only [twist,faceVariation,Pi.mul_apply,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc]
  simp only [smul_add,smul_sub,neg_smul]
  rw [sub_eq_add_neg,sub_eq_add_neg]

theorem face_response_eq (A B C D : Mat2) (K L M N : Color) :
    -reTrace (faceVariation A B C D K L M N) / 2 = faceResponse A B C D K L M N := by
  have rot (X Y R : Mat2) : trace (X * (R * Y)) = trace (R * (Y * X)) := by
    rw [trace_mul_comm,Matrix.mul_assoc]
  change -(trace (faceVariation A B C D K L M N)).re / 2 = _
  rw [faceVariation,trace_smul,smul_eq_mul,trace_sub,trace_sub,trace_add,
    rot A _ L.val,rot _ _ M.val,trace_mul_comm _ N.val]
  simp only [faceResponse,loopPair,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.sub_im,Complex.add_im]
  ring

theorem face_action_rate {A B C D : ℝ → Mat2} {t : ℝ} {K L M N : Color}
    (ha : HasDerivAt A (twist K (A t)) t) (hb : HasDerivAt B (twist L (B t)) t)
    (hc : HasDerivAt C (twist M (C t)) t) (hd : HasDerivAt D (twist N (D t)) t) :
    HasDerivAt (fun u => wilsonActionMat (A u * B u * (C u)ᴴ * (D u)ᴴ) / 2)
      (faceResponse (A t) (B t) (C t) (D t) K L M N) t := by
  have h := reTrace.hasFDerivAt.comp_hasDerivAt t (face_matrix_rate ha hb hc hd)
  exact ((h.const_sub ((2 : ℕ) : ℝ)).div_const 2).congr_deriv (face_response_eq _ _ _ _ _ _ _ _)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def planeResponse (U : Links n) (E : Electric n) (a b : Fin 3) : ℝ :=
  ∑ x, faceResponse (U a x) (U b (after a x)) (U a (after b x)) (U b x)
    (E a x) (E b (after a x)) (E a (after b x)) (E b x)

theorem wilson_rate {U : ℝ → Links n} {E : Electric n} {t : ℝ}
    (hd : ∀ a x, HasDerivAt (fun u => U u a x) (twist (E a x) (U t a x)) t) :
    HasDerivAt (fun u => wilson (U u)) (∑ a, planeResponse (U t) E a (a+1)) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      face_action_rate (hd a x) (hd (a+1) (after a x)) (hd a (after (a+1) x)) (hd (a+1) x)

end SeedCore.V5.B1YM
