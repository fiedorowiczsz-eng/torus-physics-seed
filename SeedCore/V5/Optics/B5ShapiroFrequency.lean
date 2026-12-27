import SeedCore.V5.Optics.B5ShapiroSymbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Częstość ustalona w jednostkach fizycznych. Dla długości komórki h
częstość w jednostkach kratowych wynosi τ = h Ω. Wyznaczamy z niej
liczbę falową oraz jawne oszacowanie obu poprawek dyspersyjnych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real

variable {dt τ k : ℝ}

theorem calibrated_bound (hd : dt ≠ 0) (τ : ℝ) : |calibrated dt τ| ≤ |τ| := by
  rw [calibrated, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (abs_pos.mpr hd)]
  have hs : |sin (dt * τ / 2)| ≤ |dt * τ / 2| := abs_sin_le_abs
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  nlinarith

def physicalMode (dt τ : ℝ) : ℝ := angle 1 (calibrated dt τ)

/-- Proste wystarczające warunki rozdzielczości. Nie zakładamy
istnienia rzeczywistej liczby falowej realizującej tę częstość. -/
theorem resolved_frequency (hd : dt ≠ 0) (hn : τ ≠ 0) (hx : |τ| < 1) (ht : |dt * τ| < 1) :
    let z := physicalMode dt τ
    1 / 2 ≤ cos (z / 2) ∧ sin (z / 2) ≠ 0 ∧ |dt * omega 1 z / 2| < 1 ∧
    yeeOmega dt 1 z = τ ∧ sin (z / 2) ^ 2 ≤ (τ / 2) ^ 2 := by
  let w := calibrated dt τ
  let z := physicalMode dt τ
  have hw : |w| ≤ |τ| := calibrated_bound hd _
  have hb : |1 * w / 2| < 1 := by
    rw [one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ha : dt * τ = angle dt w := by
    apply angle_unique (by linarith [two_le_pi])
    unfold w calibrated
    field_simp
  have hnw : w ≠ 0 := by
    intro hz
    rw [hz, angle, mul_zero, zero_div, arcsin_zero, mul_zero] at ha
    exact mul_ne_zero hd hn ha
  have hs : sin (z / 2) = w / 2 := by
    exact (angle_dispersion hb.le).trans (by ring)
  have he : omega 1 z = w := by rw [omega, hs]; ring
  have hsq : sin (z / 2) ^ 2 ≤ (τ / 2) ^ 2 := by
    rw [hs, div_pow, div_pow]
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr hw) (by norm_num)
  have hc : 0 < cos (z / 2) := clockCos_pos hb
  refine ⟨?_, ?_, ?_, ?_, hsq⟩
  · have hh := abs_lt.mp hx
    change 1 / 2 ≤ cos (z / 2)
    nlinarith [sin_sq_add_cos_sq (z / 2), hh.1, hh.2]
  · change sin (z / 2) ≠ 0
    rw [hs]
    positivity
  · change |dt * omega 1 z / 2| < 1
    rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    rw [abs_mul] at ht
    linarith [mul_le_mul_of_nonneg_left hw (abs_nonneg dt)]
  · change yeeOmega dt 1 z = τ
    rw [yeeOmega, he, ← ha, mul_div_cancel_left₀ _ hd]

private theorem factor_bound {c d s : ℝ} (hc : 1 / 2 ≤ c) (hd : 0 < d)
    (hc1 : c ≤ 1) (hd1 : d ≤ 1) (hc2 : s ^ 2 + c ^ 2 = 1)
    (hd2 : d ^ 2 = 1 - (dt * s) ^ 2) :
    |d * (c ^ 3)⁻¹| ≤ 8 ∧ |d * (c ^ 3)⁻¹ - 1| ≤ 8 * (dt ^ 2 + 3) * s ^ 2 := by
  have hpos : 0 < c := by linarith
  have hc3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hc 3
  have hi : (c ^ 3)⁻¹ ≤ 8 := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    linarith
  have hv : 1 - d ≤ (dt * s) ^ 2 := by
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hu : 1 - c ^ 3 ≤ 3 * s ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (1 - c)) (by linarith : 0 ≤ 2 + c),
      mul_nonneg hpos.le (sub_nonneg.mpr hc1)]
  have ha : |d - c ^ 3| ≤ (dt ^ 2 + 3) * s ^ 2 := by
    have hc' : c ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hpos.le hc1 3
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (dt * s), sq_nonneg s]
  constructor
  · rw [abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hd1).trans hi
  · have he : d * (c ^ 3)⁻¹ - 1 = (d - c ^ 3) * (c ^ 3)⁻¹ := by
      rw [sub_mul, mul_inv_cancel₀ (by positivity)]
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < (c ^ 3)⁻¹)]
    exact (mul_le_mul ha hi (by positivity) (by positivity)).trans_eq (by ring)

theorem sampling_factor_error (hc : 1 / 2 ≤ cos (k / 2)) (ht : |dt * omega 1 k / 2| < 1) :
    let F := clockCos dt (omega 1 k) * (cos (k / 2) ^ 3)⁻¹
    |F| ≤ 8 ∧ |F - 1| ≤ 8 * (dt ^ 2 + 3) * sin (k / 2) ^ 2 := by
  have hd : clockCos dt (omega 1 k) ^ 2 = 1 - (dt * sin (k / 2)) ^ 2 := by
    rw [clockCos, cos_sq', angle_dispersion ht.le, omega]
    ring
  exact factor_bound hc (clockCos_pos ht) (cos_le_one _) (cos_le_one _)
    (sin_sq_add_cos_sq _) hd

end SeedCore.V5.B5Shapiro
