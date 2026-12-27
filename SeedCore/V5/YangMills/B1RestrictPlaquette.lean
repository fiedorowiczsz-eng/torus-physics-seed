import SeedCore.V5.YangMills.B1RestrictColour
import SeedCore.V5.YangMills.B1RestrictTangent
import SeedCore.V5.YangMills.B1RestrictWilson

/-!
# Różniczka działania Wilsona we wszystkich kierunkach SU(2)

Każdy z czterech czynników w śladzie ma własną styczną. Po podstawieniu
łączy stabilizatora część poprzeczna znika dzięki cykliczności śladu,
bez dodatkowych założeń o składowych siły.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

/-- Pochodna 2 − Re tr przy wstawieniu iK przed iloczynem P. -/
def traceWork (K P : Mat2) : ℝ := -(Complex.I * (K * P).trace).re

theorem traceWork_hopf (hu : normSq u = 1) {K : Mat2} (hK : IsSu2Alg K) (θ : ℝ) :
    traceWork K (hopfRot θ u) = 2 * Real.sin θ * axis u K := by
  simp only [traceWork, axis, colourPair, hopfRot, hu, Complex.ofReal_one, div_one,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
    hK.2, smul_zero, zero_add]
  simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Wkład czterech krawędzi w kolejności zgodnej z definicją plakietki L3. -/
theorem wilson_four_rate {A B C D : ℝ → Mat2} {K L M N : Mat2} {t : ℝ}
    (hM : IsSu2Alg M) (hN : IsSu2Alg N)
    (hA : MRate A (Complex.I • (K * A t)) t)
    (hB : MRate B (Complex.I • (L * B t)) t)
    (hC : MRate C (Complex.I • (M * C t)) t)
    (hD : MRate D (Complex.I • (N * D t)) t) :
    HasDerivAt (fun s => wilsonActionMat (A s * B s * (C s)ᴴ * (D s)ᴴ))
      (traceWork K (A t * B t * (C t)ᴴ * (D t)ᴴ) +
       traceWork L (B t * (C t)ᴴ * (D t)ᴴ * A t) -
       traceWork M ((D t)ᴴ * A t * B t * (C t)ᴴ) -
       traceWork N (A t * B t * (C t)ᴴ * (D t)ᴴ)) t := by
  have he₂ : (A t * (L * (B t * ((C t)ᴴ * (D t)ᴴ)))).trace =
      (L * (B t * ((C t)ᴴ * ((D t)ᴴ * A t)))).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have he₃ : (A t * (B t * ((C t)ᴴ * (M * (D t)ᴴ)))).trace =
      (M * ((D t)ᴴ * (A t * (B t * (C t)ᴴ)))).trace := by
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (A t * B t * (C t)ᴴ) (M * (D t)ᴴ)
  have he₄ : (A t * (B t * ((C t)ᴴ * ((D t)ᴴ * N)))).trace =
      (N * (A t * (B t * ((C t)ᴴ * (D t)ᴴ)))).trace := by
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (A t * B t * (C t)ᴴ * (D t)ᴴ) N
  have h := ((hA.mul hB).mul (hC.adj_turn hM)).mul (hD.adj_turn hN)
  simp only [wilsonActionMat, Nat.cast_ofNat]
  refine (h.trace_re.const_sub 2).congr_deriv ?_
  simp only [traceWork, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, Matrix.trace_add, Matrix.trace_smul, he₂, he₃, he₄,
    smul_eq_mul, neg_mul, Complex.add_re, Complex.neg_re]
  ring

def axisField (u : SeedPair) (K : NonAbelianLinks n 2) : LinkArray n :=
  fun a x => axis u (K a x)

variable [∀ a, NeZero (n a)]

/-- Pochodna lokalna zależy tylko od składowych osiowych. -/
theorem plaquette_left_rate (hu : normSq u = 1) {A : LinkArray n}
    {K : NonAbelianLinks n 2} (hK : AlgLinks K)
    {γ : ℝ → NonAbelianLinks n 2} (hγ : LeftPath (embed u q A) K γ)
    (a b : Fin 3) (x : Sites n) :
    HasDerivAt (fun t => wilsonPlaquetteAction (γ t) a b x)
      (2 * Real.sin (q * flux A a b x) * flux (axisField u K) a b x) 0 := by
  have ht (i : Fin 3) (y : Sites n) :
      MRate (fun t => γ t i y) (Complex.I • (K i y * γ 0 i y)) 0 := by
    rw [hγ.1]
    exact hγ.2.2 i y
  have h := wilson_four_rate (hK a (after b x)) (hK b x)
    (ht a x) (ht b (after a x)) (ht a (after b x)) (ht b x)
  refine h.congr_deriv ?_
  have h₁ : q * A a x + q * A b (after a x) + -(q * A a (after b x)) + -(q * A b x) =
      q * flux A a b x := by unfold flux; ring
  have h₂ : q * A b (after a x) + -(q * A a (after b x)) + -(q * A b x) + q * A a x =
      q * flux A a b x := by unfold flux; ring
  have h₃ : -(q * A b x) + q * A a x + q * A b (after a x) + -(q * A a (after b x)) =
      q * flux A a b x := by unfold flux; ring
  simp only [hγ.1, embed, hopf_adj hu, hopf_add hu, h₁, h₂, h₃, traceWork_hopf hu (hK _ _)]
  unfold flux axisField
  ring

/-- Różniczka pełnej energii Wilsona. Dla K = q δA · Φ dostajemy
dokładnie parowanie δA z siłą magnetyczną Wilsona. -/
theorem wilson_left_rate (hu : normSq u = 1) (hq : q ≠ 0) {A : LinkArray n}
    {K : NonAbelianLinks n 2} (hK : AlgLinks K)
    {γ : ℝ → NonAbelianLinks n 2} (hγ : LeftPath (embed u q A) K γ) :
    HasDerivAt (fun t => wilsonEnergy q (γ t))
      (linkPair (axisField u K) (wilsonMagnetic q A) / q) 0 := by
  let D := axisField u K
  have h := faceSum_derivative (F := fun t => wilsonPlaquetteAction (γ t))
    (V := fun a b x => 2 * Real.sin (q * flux A a b x) * flux D a b x)
    (plaquette_left_rate hu hK hγ)
  refine (h.div_const (4 * q ^ 2)).congr_deriv ?_
  have he : linkPair D (wilsonMagnetic q A) / q =
      faceSum (fun a b x => flux D a b x * sineFlux q A a b x) / (2 * q) := by
    rw [← coDiv_pair D _ (sineFlux_skew q A), wilsonMagnetic]
    field_simp
  rw [he]
  simp only [faceSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => ?_
  unfold sineFlux wilsonSlope
  field_simp
  ring

/-- Cała różniczka JR po łączach w dowolnym kierunku nieabelowym.
Zmiana dotyczy wszystkich krawędzi jednocześnie. -/
theorem jr_left_rate (m r gY : ℝ) {U K : NonAbelianLinks n 2}
    {γ : ℝ → NonAbelianLinks n 2} (hγ : LeftPath U K γ)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) :
    HasDerivAt (fun t => jrEnergy m r gY (γ t) Φ Ψ)
      (∑ a, ∑ x, jrCurrent (K a x) r U Ψ a x) 0 := by
  simp only [jrEnergy_decomp]
  refine HasDerivAt.const_add _ (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_)
  rw [jrCurrent_eval]
  have h := (hγ.2.2 a x).bond r a (Ψ x) (Ψ (after a x))
  have hs (M : Mat2) : jrBond r a (Complex.I • M) (Ψ x) (Ψ (after a x)) =
      Complex.I * jrBond r a M (Ψ x) (Ψ (after a x)) := by
    rw [jrBond, actSpinor_smul, jrInner_smul, jrBond]
  rw [hs] at h
  exact h

end SeedCore.V5.B1Restrict
