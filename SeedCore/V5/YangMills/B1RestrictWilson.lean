import SeedCore.V5.YangMills.B1RestrictFlux
import SeedCore.L5_HopfEmbedding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Działanie Wilsona i ścisłość porównania z Maxwellem

W konwencji SEED działanie jednej plakietki SU(2) wynosi 2 − Re tr.
Dla q ≠ 0 dzielimy sumę po uporządkowanych parach kierunków przez 4 q².
Po tej normalizacji kwadratowy człon rozwinięcia ma współczynnik L4.
Wszystkie porównania z niezerowym sprzężeniem są globalne w strumieniu.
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
open SeedCore.L5_HopfEmbedding
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

def wilsonFace (q f : ℝ) : ℝ := (1 - Real.cos (q * f)) / q ^ 2

def wilsonSlope (q f : ℝ) : ℝ := Real.sin (q * f) / q

theorem wilsonFace_derivative (hq : q ≠ 0) {f : ℝ → ℝ} {v t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => wilsonFace q (f s)) (v * wilsonSlope q (f t)) t := by
  refine ((((hf.const_mul q).cos.const_sub 1).div_const (q ^ 2))).congr_deriv ?_
  unfold wilsonSlope
  field_simp

/-- Ścisłe osłabienie po sparowaniu siły z kierunkiem strumienia.
Znak q może być dowolny. -/
theorem slope_gap_pos (hq : q ≠ 0) {f : ℝ} (hf : f ≠ 0) :
    0 < f * f - f * wilsonSlope q f := by
  have he : f * f - f * wilsonSlope q f =
      (q * f) * (q * f - Real.sin (q * f)) / q ^ 2 := by
    unfold wilsonSlope
    field_simp
  rw [he]
  apply div_pos _ (sq_pos_of_ne_zero hq)
  rcases lt_or_gt_of_ne (mul_ne_zero hq hf) with h | h
  · exact mul_pos_of_neg_of_neg h (sub_neg.mpr (Real.lt_sin h))
  · exact mul_pos h (sub_pos.mpr (Real.sin_lt h))

theorem slope_gap_nonneg (hq : q ≠ 0) (f : ℝ) :
    0 ≤ f * f - f * wilsonSlope q f := by
  by_cases hf : f = 0
  · simp [hf]
  · exact (slope_gap_pos hq hf).le

theorem face_gap_pos (hq : q ≠ 0) {f : ℝ} (hf : f ≠ 0) :
    0 < f ^ 2 - 2 * wilsonFace q f := by
  have h : Real.sin (q * f / 2) ^ 2 < (q * f / 2) ^ 2 :=
    Real.sin_sq_lt_sq (div_ne_zero (mul_ne_zero hq hf) (by norm_num))
  have hc : Real.cos (q * f) = 1 - 2 * Real.sin (q * f / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using
      Real.cos_two_mul_eq_one_sub (q * f / 2)
  unfold wilsonFace
  rw [hc, sub_pos, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_ne_zero hq)]
  linarith

theorem face_gap_nonneg (hq : q ≠ 0) (f : ℝ) :
    0 ≤ f ^ 2 - 2 * wilsonFace q f := by
  by_cases hf : f = 0
  · simp [wilsonFace, hf]
  · exact (face_gap_pos hq hf).le

theorem faceSum_derivative {F : ℝ → Faces n} {V : Faces n} {t : ℝ}
    (h : ∀ a b x, HasDerivAt (fun s => F s a b x) (V a b x) t) :
    HasDerivAt (fun s => faceSum (F s)) (faceSum V) t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => h a b x

variable [∀ a, NeZero (n a)]

def wilsonEnergy (q : ℝ) (U : NonAbelianLinks n 2) : ℝ :=
  faceSum (wilsonPlaquetteAction U) / (4 * q ^ 2)

def sineFlux (q : ℝ) (A : LinkArray n) : Faces n :=
  fun a b x => wilsonSlope q (flux A a b x)

def wilsonMagnetic (q : ℝ) (A : LinkArray n) : LinkArray n := coDiv (sineFlux q A)

theorem sineFlux_skew (q : ℝ) (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    sineFlux q A a b x = -sineFlux q A b a x := by
  unfold sineFlux wilsonSlope
  rw [flux_skew A a b, mul_neg, Real.sin_neg, neg_div]

theorem divergence_wilsonMagnetic (q : ℝ) (A : LinkArray n) (x : Sites n) :
    divergence (wilsonMagnetic q A) x = 0 :=
  divergence_coDiv _ (sineFlux_skew q A) x

theorem wilsonEnergy_embed (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    wilsonEnergy q (embed u q A) =
      faceSum (fun a b x => wilsonFace q (flux A a b x)) / 2 := by
  simp only [wilsonEnergy, faceSum, Finset.sum_div, wilsonAction_embed hu,
    abelian_wilsonAction_eq_one_sub_cos]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun x _ => ?_
  unfold wilsonFace
  field_simp
  ring

theorem flux_derivative {A : ℝ → LinkArray n} {D : LinkArray n} {t : ℝ}
    (hA : ∀ a x, HasDerivAt (fun s => A s a x) (D a x) t)
    (a b : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => flux (A s) a b x) (flux D a b x) t :=
  (((hA a x).add (hA b (after a x))).sub (hA a (after b x))).sub (hA b x)

/-- Pochodna faktycznego funkcjonału macierzowego z L3 po osadzeniu,
dla dowolnej drogi potencjału rzeczywistego. -/
theorem wilsonEnergy_derivative (hu : normSq u = 1) (hq : q ≠ 0)
    {A : ℝ → LinkArray n} {D : LinkArray n} {t : ℝ}
    (hA : ∀ a x, HasDerivAt (fun s => A s a x) (D a x) t) :
    HasDerivAt (fun s => wilsonEnergy q (embed u q (A s)))
      (linkPair D (wilsonMagnetic q (A t))) t := by
  simp only [wilsonEnergy_embed hu hq]
  refine ((faceSum_derivative
    (F := fun s a b x => wilsonFace q (flux (A s) a b x))
    (V := fun a b x => flux D a b x * sineFlux q (A t) a b x)
    (fun a b x => wilsonFace_derivative hq (flux_derivative hA a b x))).div_const 2).congr_deriv ?_
  rw [← coDiv_pair D _ (sineFlux_skew q (A t)), wilsonMagnetic]
  ring

/-- Na torusie składniki nieliniowe nie mogą się wzajemnie skasować
w kodywergencji, o ile strumień jest rzeczywistą rotacją potencjału. -/
theorem wilsonMagnetic_eq_iff (hq : q ≠ 0) (A : LinkArray n) :
    wilsonMagnetic q A = magnetic A ↔ flux A = 0 := by
  constructor
  · intro hm
    have h := coDiv_pair A (sineFlux q A) (sineFlux_skew q A)
    rw [← wilsonMagnetic, hm, magnetic, coDiv_pair A _ (flux_skew A)] at h
    have hz : faceSum (fun a b x => flux A a b x * flux A a b x -
        flux A a b x * wilsonSlope q (flux A a b x)) = 0 :=
      (faceSum_sub (fun a b x => flux A a b x * flux A a b x)
        (fun a b x => flux A a b x * sineFlux q A a b x)).trans (sub_eq_zero.mpr h)
    funext a b x
    have he := (faceSum_zero_iff (fun i j y =>
      slope_gap_nonneg hq (flux A i j y))).mp hz a b x
    by_contra hn
    exact (slope_gap_pos hq hn).ne he.symm
  · intro h
    simp [wilsonMagnetic, sineFlux, wilsonSlope, magnetic, h, funext_iff, coDiv, diff]

theorem wilsonEnergy_le (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    wilsonEnergy q (embed u q A) ≤ emEnergy A 0 := by
  have h := faceSum_nonneg (fun a b x => face_gap_nonneg hq (flux A a b x))
  rw [faceSum_sub (fun a b x => flux A a b x ^ 2)
    (fun a b x => 2 * wilsonFace q (flux A a b x))] at h
  rw [wilsonEnergy_embed hu hq, emEnergy_faces]
  simp only [linkPair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, faceSum,
    ← Finset.mul_sum] at h ⊢
  linarith

/-- Energia także zgadza się dokładnie tylko przy zerowym strumieniu. -/
theorem wilsonEnergy_eq_iff (hu : normSq u = 1) (hq : q ≠ 0) (A : LinkArray n) :
    wilsonEnergy q (embed u q A) = emEnergy A 0 ↔ flux A = 0 := by
  rw [wilsonEnergy_embed hu hq, emEnergy_faces]
  constructor
  · intro h
    have hz : faceSum (fun a b x => flux A a b x ^ 2 -
        2 * wilsonFace q (flux A a b x)) = 0 := by
      rw [faceSum_sub (fun a b x => flux A a b x ^ 2)
        (fun a b x => 2 * wilsonFace q (flux A a b x))]
      simp only [linkPair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, faceSum,
        ← Finset.mul_sum] at h ⊢
      linarith
    funext a b x
    have he := (faceSum_zero_iff (fun i j y =>
      face_gap_nonneg hq (flux A i j y))).mp hz a b x
    by_contra hn
    exact (face_gap_pos hq hn).ne he.symm
  · intro h
    simp [linkPair, h, faceSum, wilsonFace]

end SeedCore.V5.B1Restrict
