import SeedCore.V5.YangMills.B1RestrictBound
import SeedCore.V5.YangMills.B1RestrictWilson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Kontrolowane przybliżenie Wilsona

Dla ustalonych pól porównujemy dokładne energie i prawe strony równań.
Oszacowanie siły wykorzystuje cztery przyległe plakietki. Wstawienie
rozwiązania L5 daje kontrolę reszty równania na całej osi czasu.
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

theorem wilson_slope_error (hq : q ≠ 0) (f : ℝ) :
    |f - wilsonSlope q f| ≤ q ^ 2 * |f| ^ 3 / 6 := by
  have he : f - wilsonSlope q f = (q * f - Real.sin (q * f)) / q := by
    unfold wilsonSlope
    field_simp
  rw [he, abs_div, div_le_iff₀ (abs_pos.mpr hq)]
  apply (Real.abs_sub_sin_le _).trans
  rw [abs_mul, mul_pow, pow_succ |q| 2, sq_abs]
  exact le_of_eq (by ring)

theorem sin_square_error (x : ℝ) : x ^ 2 - Real.sin x ^ 2 ≤ x ^ 4 / 3 := by
  have hs : |x + Real.sin x| ≤ 2 * |x| := by
    linarith [abs_add_le x (Real.sin x), Real.abs_sin_le_abs (x := x)]
  rw [sq_sub_sq, mul_comm (x + _)]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul (Real.abs_sub_sin_le x) hs (abs_nonneg _) (by positivity)).trans
  rw [show |x| ^ 3 / 6 * (2 * |x|) = (|x| ^ 2) ^ 2 / 3 by ring, sq_abs]
  exact le_of_eq (by ring)

theorem wilson_face_error (hq : q ≠ 0) (f : ℝ) :
    f ^ 2 - 2 * wilsonFace q f ≤ q ^ 2 * f ^ 4 / 12 := by
  have hc : Real.cos (q * f) = 1 - 2 * Real.sin (q * f / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using
      Real.cos_two_mul_eq_one_sub (q * f / 2)
  rw [wilsonFace, hc]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hq)
  rw [sub_mul, mul_assoc (2 : ℝ), div_mul_cancel₀ _ (pow_ne_zero _ hq)]
  linarith [sin_square_error (q * f / 2)]

variable [∀ a, NeZero (n a)] {A : LinkArray n} {M : ℝ}

theorem wilson_energy_error (hu : normSq u = 1) (hq : q ≠ 0)
    (hM : ∀ a b x, |flux A a b x| ≤ M) :
    0 ≤ emEnergy A 0 - wilsonEnergy q (embed u q A) ∧
      emEnergy A 0 - wilsonEnergy q (embed u q A) ≤ q ^ 2 * M ^ 2 / 12 * emEnergy A 0 := by
  refine ⟨sub_nonneg.mpr (wilsonEnergy_le hu hq A),?_⟩
  let c := q ^ 2 * M ^ 2 / 12
  have hh (i j x) : flux A i j x ^ 2 - 2 * wilsonFace q (flux A i j x) ≤
      c * flux A i j x ^ 2 := by
    apply (wilson_face_error hq _).trans
    have hs : flux A i j x ^ 2 ≤ M ^ 2 := sq_le_sq.mpr ((hM i j x).trans (le_abs_self _))
    unfold c
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ q ^ 2 * flux A i j x ^ 2 by positivity)]
  have he := faceSum_nonneg (fun i j x => sub_nonneg.mpr (hh i j x))
  rw [emEnergy_faces, wilsonEnergy_embed hu hq]
  simp only [faceSum, Finset.sum_sub_distrib, ← Finset.mul_sum, linkPair, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, c] at he ⊢
  linarith

theorem wilson_force_error (hq : q ≠ 0) (hM : ∀ a b x, |flux A a b x| ≤ M)
    (a : Fin 3) (x : Sites n) :
    |magnetic A a x - wilsonMagnetic q A a x| ≤ 2 * q ^ 2 * M ^ 3 / 3 := by
  let d := fun b y => flux A a b y - sineFlux q A a b y
  let c := q ^ 2 * M ^ 3 / 6
  have hd (b y) : |d b y| ≤ c :=
    (wilson_slope_error hq _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM a b y) 3)
        (sq_nonneg q)) (by norm_num))
  have hz (y) : d a y = 0 := by
    have he : flux A a a y = 0 := by linarith [flux_skew A a a y]
    simp [d, sineFlux, wilsonSlope, he]
  have he : magnetic A a x - wilsonMagnetic q A a x =
      ∑ b ∈ Finset.univ.erase a, (d b x - d b (before b x)) := by
    have hh := Finset.sum_erase_add Finset.univ (fun b => d b x - d b (before b x))
      (Finset.mem_univ a)
    rw [hz, hz, sub_self, add_zero] at hh
    rw [hh]
    simp only [magnetic, wilsonMagnetic, coDiv, diff, d, Finset.sum_sub_distrib]
    ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b ∈ Finset.univ.erase a, (c + c) :=
      Finset.sum_le_sum fun b _ => (abs_sub _ _).trans (add_le_add (hd b _) (hd b _))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num [c]
      ring

theorem wilson_residual_uniform (hu : normSq u = 1) (hq : q ≠ 0)
    {m r gY : ℝ} {Ψ : ℝ → DoubletField n} {P E : ℝ → LinkArray n}
    (hd : embeddedJRMaxwell u m r gY q Ψ P E) (t : ℝ) (a : Fin 3) (x : Sites n) :
    let R := Real.sqrt (2 * energyCeiling u m r gY q (Ψ 0,P 0,E 0))
    |deriv (fun s => E s a x) t -
      (wilsonMagnetic q (P t) a x - jrChargeCurrent u r q (embed u q (P t)) (Ψ t) a x)| ≤
        2 * q ^ 2 * R ^ 3 / 3 := by
  dsimp only
  rw [(hd.2.2 t a x).deriv, sub_sub_sub_cancel_right]
  apply wilson_force_error hq
  intro i j y
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((flux_square_bound (P t) (E t) i j y).trans
    (mul_le_mul_of_nonneg_left (jrEM_uniform_bound hu hd t) (by norm_num)))

end SeedCore.V5.B1Restrict
