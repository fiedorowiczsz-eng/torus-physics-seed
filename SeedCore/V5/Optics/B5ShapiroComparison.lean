import SeedCore.V5.Optics.B5ShapiroClock
import SeedCore.V5.Optics.B5ShapiroFrequency

/-!
Porównanie pochodnych przy tym samym kroku czasu. Zegar numeryczny
zmienia także relację między próbą przy stałym k a próbą Shapiro.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real

variable {dt k : ℝ}

/-- Dokładna różnica dwóch odpowiedzi w zegarze kroku. -/
theorem matched_minus_fixed (hd : dt ≠ 0) (hc : 0 < cos (k / 2))
    (ht : |dt * omega 1 k / 2| < 1) :
    deriv (yeeGroupSlow dt k) 1 - deriv (yeeHomSlow dt k) 1 =
      (1 - dt ^ 2) * sin (k / 2) ^ 2 / (clockCos dt (omega 1 k) * cos (k / 2) ^ 3) := by
  have hp := clockCos_pos ht
  have hs : clockCos dt (omega 1 k) ^ 2 = 1 - (dt * sin (k / 2)) ^ 2 := by
    rw [clockCos, cos_sq', angle_dispersion ht.le, omega]
    ring
  rw [(yee_shapiro_group_index_derivative hd hc ht).deriv, (yee_hom_index_derivative hd hc ht).deriv]
  field_simp
  nlinarith [sin_sq_add_cos_sq (k / 2)]

/-- W paśmie nośnej czynnik L7b w czasie kroku jest większy od L7a
dokładnie przy `|dt| < 1`. Znak może się odwrócić dla wąskiego pasma. -/
theorem matched_gt_fixed_iff (hd : dt ≠ 0) (hc : 0 < cos (k / 2))
    (hs : sin (k / 2) ≠ 0) (ht : |dt * omega 1 k / 2| < 1) :
    deriv (yeeHomSlow dt k) 1 < deriv (yeeGroupSlow dt k) 1 ↔ |dt| < 1 := by
  have hp := clockCos_pos ht
  rw [← sub_pos, matched_minus_fixed hd hc ht, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hs), abs_lt]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨hl, hr⟩
    nlinarith

/-- Oddzielenie odpowiedzi fazowej od grupowej dla skończonego kroku. -/
theorem phase_vs_fixed (hd : dt ≠ 0) (hc : 0 < cos (k / 2))
    (hs : sin (k / 2) ≠ 0) (ht : |dt * omega 1 k / 2| < 1) :
    |deriv (yeePhaseSlow dt k) 1| ≤ deriv (phaseSlow k) 1 ∧
    deriv (phaseSlow k) 1 < deriv (yeeHomSlow dt k) 1 := by
  have hw : omega 1 k ≠ 0 := by unfold omega; positivity
  have hh := calibrated_bound hd (yeeOmega dt 1 k)
  rw [calibrated_yee hd ht.le] at hh
  have hn : yeeOmega dt 1 k ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hh
    exact (abs_pos.mpr hw).not_ge hh
  rw [(yee_shapiro_phase_index_derivative (dt := dt) hc).deriv,
    (shapiro_phase_index_derivative hc hs).deriv, (yee_hom_index_derivative hd hc ht).deriv]
  constructor
  · rw [abs_div, abs_div, abs_of_pos hc, div_le_iff₀ (abs_pos.mpr hn), div_le_iff₀ hc,
      mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
    exact hh
  · exact (inv_lt_inv₀ hc (mul_pos hc (clockCos_pos ht))).mpr
      (mul_lt_of_lt_one_right hc (clockCos_lt_one ht hd hw))

/-- Przy jednostkowym osiowym kroku w próżni dyspersje czasu i przestrzeni
znoszą się na gałęzi głównej. Jest to własność modu osiowego. -/
theorem axial_unit_clock (hk : |k| ≤ π) (hc : 0 < cos (k / 2)) :
    yeeOmega 1 1 k = k ∧ HasDerivAt (yeeOmega 1 1) 1 k ∧
    deriv (yeeGroupSlow 1 k) 1 = deriv (yeeHomSlow 1 k) 1 := by
  have ht := spatial_band hc
  constructor
  · rw [yeeOmega, div_one]
    exact refracted_at_one hk
  constructor
  · have hu := yeeOmega_derivative one_ne_zero ht
    rwa [clockCos_vacuum hc, div_one, div_self hc.ne'] at hu
  · rw [← sub_eq_zero, matched_minus_fixed one_ne_zero hc ht]
    norm_num

end SeedCore.V5.B5Shapiro
