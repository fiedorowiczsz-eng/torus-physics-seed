import SeedCore.V5.YangMills.B1RestrictCap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Ostre kryteria zgodności przedłużonej energii i jej różniczki

Poniżej połowy drogi do cięcia i na samym progu działanie oraz siła
są dokładnie kwadratowe i liniowe. Poza tym przedziałem każda niezgodna
plakietka daje ściśle dodatni wkład do obu defektów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open scoped Topology


open Real (pi)

def capSlope (θ : ℝ) : ℝ := capPrime (2 * (1 - Real.cos θ)) * Real.sin θ

theorem capSlope_neg (θ : ℝ) : capSlope (-θ) = -capSlope θ := by
  rw [capSlope, capSlope, Real.sin_neg, Real.cos_neg, mul_neg]

theorem half_cos {θ : ℝ} (h : |θ| ≤ pi / 2) : 0 ≤ Real.cos θ :=
  Real.cos_nonneg_of_mem_Icc (by rw [abs_le] at h; exact ⟨by linarith [h.1], h.2⟩)

theorem capSlope_exact {θ : ℝ} (h : |θ| ≤ pi / 2) : capSlope θ = θ := by
  have hp := Real.pi_pos
  rw [capSlope, capPrime, show 1 - 2 * (1 - Real.cos θ) / 2 = Real.cos θ by ring,
    max_eq_right (half_cos h), ← Real.cos_abs θ,
    Real.arccos_cos (abs_nonneg _) (by linarith)]
  have he : Real.sinc |θ| = Real.sinc θ := by
    rcases le_total 0 θ with hl | hr
    · rw [abs_of_nonneg hl]
    · rw [abs_of_nonpos hr, Real.sinc_neg]
  rw [he]
  by_cases hz : θ = 0
  · simp [hz]
  have hs : Real.sinc θ ≠ 0 := (Real.sinc_pos (by linarith : |θ| < pi)).ne'
  apply mul_left_cancel₀ hs
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, Real.sinc_of_ne_zero hz, div_mul_cancel₀ _ hz]

theorem capSlope_bound (θ : ℝ) : |capSlope θ| ≤ pi / 2 := by
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have hh : |(θ : Real.Angle).toReal| ≤ pi / 2 :=
      Real.Angle.cos_nonneg_iff_abs_toReal_le_pi_div_two.mp hc
    have he : capSlope (θ : Real.Angle).toReal = capSlope θ := by
      simp only [capSlope, Real.Angle.sin_toReal, Real.Angle.cos_toReal,
        Real.Angle.sin_coe, Real.Angle.cos_coe]
    rwa [← he, capSlope_exact hh]
  · rw [capSlope, capPrime_tail (by linarith : 2 ≤ 2 * (1 - Real.cos θ)), abs_mul,
      abs_of_pos (by positivity : 0 < pi / 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

theorem capSlope_gap (θ : ℝ) : 0 ≤ θ * θ - θ * capSlope θ := by
  rcases le_total |θ| (pi / 2) with h | h
  · rw [capSlope_exact h, sub_self]
  · have hs := sq_le_sq.mpr ((capSlope_bound θ).trans h)
    nlinarith [sq_nonneg (θ - capSlope θ)]

theorem capSlope_gap_iff (θ : ℝ) : θ * θ - θ * capSlope θ = 0 ↔ |θ| ≤ pi / 2 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp (show θ * (θ - capSlope θ) = 0 by linarith) with he | he
    · rw [he, abs_zero]; positivity
    · exact (congrArg abs (sub_eq_zero.mp he)).le.trans (capSlope_bound θ)
  · intro h
    rw [capSlope_exact h, sub_self]

theorem capAngle_exact {θ : ℝ} (h : |θ| ≤ pi / 2) :
    capAngle (2 * (1 - Real.cos θ)) = θ ^ 2 := by
  have hl : 0 ≤ 2 * (1 - Real.cos θ) := by linarith [Real.cos_le_one θ]
  have ht : 2 * (1 - Real.cos θ) ≤ 2 := by linarith [half_cos h]
  rw [capAngle, ite_eq_left ht, capCore_eq hl (by linarith), squareAngle_eval
    (by linarith [Real.pi_pos] : |θ| ≤ pi)]

theorem capAngle_strict {θ : ℝ} (h : pi / 2 < |θ|) :
    capAngle (2 * (1 - Real.cos θ)) < θ ^ 2 := by
  rcases le_or_gt 0 (Real.cos θ) with hc | hc
  · have hh : |(θ : Real.Angle).toReal| ≤ pi / 2 :=
      Real.Angle.cos_nonneg_iff_abs_toReal_le_pi_div_two.mp hc
    have he : Real.cos (θ : Real.Angle).toReal = Real.cos θ :=
      Real.Angle.cos_toReal _
    rw [← he, capAngle_exact hh]
    exact sq_lt_sq.mpr (hh.trans_lt h)
  · rw [capAngle, ite_eq_right (show ¬2 * (1 - Real.cos θ) ≤ 2 by linarith), capTail,
      ← sq_abs θ]
    have hs := Real.sin_lt (show 0 < |θ| - pi / 2 by linarith)
    rw [Real.sin_sub_pi_div_two, Real.cos_abs] at hs
    nlinarith [mul_lt_mul_of_pos_left hs Real.pi_pos, sq_nonneg (|θ| - pi / 2)]

theorem capAngle_gap (θ : ℝ) : 0 ≤ θ ^ 2 - capAngle (2 * (1 - Real.cos θ)) := by
  rcases le_or_gt |θ| (pi / 2) with h | h
  · rw [capAngle_exact h, sub_self]
  · exact sub_nonneg.mpr (capAngle_strict h).le

theorem capAngle_gap_iff (θ : ℝ) :
    θ ^ 2 - capAngle (2 * (1 - Real.cos θ)) = 0 ↔ |θ| ≤ pi / 2 :=
  ⟨fun h => le_of_not_gt fun h' => (capAngle_strict h').ne (sub_eq_zero.mp h).symm,
    fun h => sub_eq_zero.mpr (capAngle_exact h).symm⟩

end SeedCore.V5.B1Restrict
