import SeedCore.L5_DiscreteOpticalInvariants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
Symbol osiowy przy kroku przestrzennym równym 1. Rozróżniamy częstość
przestrzennego operatora SEED i częstość wyznaczoną przez fazę iteracji.
Pochodne dotyczą rzeczywistej zmiennej symbolu. Na torusie dozwolone są
tylko jego próbki zgodne z okresem.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_DiscreteOpticalInvariants

/-- Podpisana gałąź dyspersji przestrzennej SEED. -/
def omega (ν k : ℝ) : ℝ := 2 * sin (k / 2) / ν

/-- Faza na krok dla `a = Δt`, liczba falowa przy `a = ν`. -/
def angle (a w : ℝ) : ℝ := 2 * arcsin (a * w / 2)

/-- Współczynnik konwersji częstości. Wykorzystujemy go w otwartym paśmie. -/
def clockCos (a w : ℝ) : ℝ := cos (angle a w / 2)

/-- Częstość w czasie dyskretnym na gałęzi głównej. -/
def yeeOmega (dt ν k : ℝ) : ℝ := angle dt (omega ν k) / dt

/-- Powrót od częstości w czasie dyskretnym do parametru spektralnego. -/
def calibrated (dt Ω : ℝ) : ℝ := 2 * sin (dt * Ω / 2) / dt

/-- Liczba falowa w ośrodku o współczynniku `ν` przy częstości z próżni. -/
def refracted (k₀ ν : ℝ) : ℝ := angle ν (omega 1 k₀)

theorem angle_half (a w : ℝ) : angle a w / 2 = arcsin (a * w / 2) := by
  unfold angle
  ring

theorem angle_dispersion {a w : ℝ} (h : |a * w / 2| ≤ 1) :
    sin (angle a w / 2) = w * a / 2 := by
  rw [angle_half, sin_arcsin (abs_le.mp h).1 (abs_le.mp h).2, mul_comm a]

theorem angle_unique {a w θ : ℝ} (hθ : |θ| ≤ π)
    (hs : sin (θ / 2) = w * a / 2) : θ = angle a w := by
  obtain ⟨hl, hr⟩ := abs_le.mp hθ
  unfold angle
  rw [mul_comm a, ← hs, arcsin_sin (by linarith) (by linarith)]
  ring

theorem no_real_angle {a w : ℝ} (h : 1 < |a * w / 2|) :
    ¬ ∃ θ : ℝ, sin (θ / 2) = w * a / 2 := by
  rintro ⟨θ, he⟩
  rw [mul_comm a, ← he] at h
  exact (not_lt_of_ge (abs_sin_le_one _)) h

theorem clockCos_eq (a w : ℝ) : clockCos a w = √(1 - (a * w / 2) ^ 2) := by
  rw [clockCos, angle_half, cos_arcsin]

theorem clockCos_pos {a w : ℝ} (h : |a * w / 2| < 1) : 0 < clockCos a w := by
  rw [clockCos_eq, Real.sqrt_pos]
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  nlinarith

theorem clockCos_lt_one {a w : ℝ} (h : |a * w / 2| < 1) (ha : a ≠ 0) (hw : w ≠ 0) :
    clockCos a w < 1 := by
  have hp := clockCos_pos h
  have hs : (clockCos a w) ^ 2 = 1 - (w * a / 2) ^ 2 := by
    unfold clockCos
    rw [Real.cos_sq', angle_dispersion h.le]
  have hn : w * a / 2 ≠ 0 := by positivity
  nlinarith [sq_pos_of_ne_zero hn]

theorem angle_derivative {a w : ℝ} (h : |a * w / 2| < 1) :
    HasDerivAt (angle a) (a / clockCos a w) w := by
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hi : HasDerivAt (fun z : ℝ => a * z / 2) (a / 2) w := by
    simpa using ((hasDerivAt_id w).const_mul a).div_const 2
  have hd := ((Real.hasDerivAt_arcsin hl.ne' hr.ne).comp w hi).const_mul 2
  refine hd.congr_deriv ?_
  rw [clockCos_eq]
  ring

theorem omega_derivative (ν k : ℝ) :
    HasDerivAt (omega ν) (cos (k / 2) / ν) k := by
  have hi := ((hasDerivAt_id k).div_const 2).sin
  refine ((hi.const_mul 2).div_const ν).congr_deriv ?_
  simp only [id]
  ring

theorem yee_dispersion {dt ν k : ℝ} (ht : dt ≠ 0) (h : |dt * omega ν k / 2| ≤ 1) :
    sin (dt * yeeOmega dt ν k / 2) = dt * sin (k / 2) / ν := by
  rw [yeeOmega, mul_div_cancel₀ _ ht, angle_dispersion h, omega]
  ring

theorem calibrated_yee {dt ν k : ℝ} (ht : dt ≠ 0) (h : |dt * omega ν k / 2| ≤ 1) :
    calibrated dt (yeeOmega dt ν k) = omega ν k := by
  rw [calibrated, yee_dispersion ht h, omega]
  field_simp

/-- Prędkość grupowa względem zegara kroku, wyprowadzona przez różniczkowanie. -/
theorem yeeOmega_derivative {dt ν k : ℝ} (ht : dt ≠ 0)
    (h : |dt * omega ν k / 2| < 1) :
    HasDerivAt (yeeOmega dt ν) (cos (k / 2) / ν / clockCos dt (omega ν k)) k := by
  have hd := ((angle_derivative h).comp k (omega_derivative ν k)).div_const dt
  refine hd.congr_deriv ?_
  field_simp

theorem calibrated_derivative (dt Ω : ℝ) (ht : dt ≠ 0) :
    HasDerivAt (calibrated dt) (cos (dt * Ω / 2)) Ω := by
  have h := (((hasDerivAt_id Ω).const_mul dt).div_const 2).sin
  refine ((h.const_mul 2).div_const dt).congr_deriv ?_
  simp only [id]
  field_simp

theorem spatial_band {k : ℝ} (hc : 0 < cos (k / 2)) : |(1 : ℝ) * omega 1 k / 2| < 1 := by
  have hs : sin (k / 2) ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq (k / 2)]
  rw [show (1 : ℝ) * omega 1 k / 2 = sin (k / 2) by unfold omega; ring]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

theorem refraction_law {k₀ ν : ℝ} (h : |ν * omega 1 k₀ / 2| ≤ 1) :
    sin (refracted k₀ ν / 2) = ν * sin (k₀ / 2) := by
  rw [refracted, angle_dispersion h, omega]
  ring

theorem refracted_omega {k₀ ν : ℝ} (hν : ν ≠ 0) (h : |ν * omega 1 k₀ / 2| ≤ 1) :
    omega ν (refracted k₀ ν) = omega 1 k₀ := by
  rw [omega, refraction_law h, omega]
  field_simp

/-- Stała `ω` oznacza także stałą fazę kroku przy tym samym `dt`. -/
theorem refracted_yeeOmega {dt k₀ ν : ℝ} (hν : ν ≠ 0) (h : |ν * omega 1 k₀ / 2| ≤ 1) :
    yeeOmega dt ν (refracted k₀ ν) = yeeOmega dt 1 k₀ := by
  rw [yeeOmega, refracted_omega hν h, yeeOmega]

theorem refracted_at_one {k₀ : ℝ} (hk : |k₀| ≤ π) : refracted k₀ 1 = k₀ := by
  symm
  apply angle_unique hk
  unfold omega
  ring

/-- Rzeczywista gałąź przy częstości z próżni istnieje dokładnie w tym paśmie. -/
theorem refraction_exists_iff (k₀ : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    (∃ k, omega ν k = omega 1 k₀) ↔ |ν * omega 1 k₀ / 2| ≤ 1 := by
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk, omega, mul_div_cancel₀ _ hν, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact abs_sin_le_one _
  · intro h
    exact ⟨_, refracted_omega hν h⟩

theorem clockCos_vacuum {k₀ : ℝ} (hc : 0 < cos (k₀ / 2)) :
    clockCos 1 (omega 1 k₀) = cos (k₀ / 2) := by
  rw [clockCos_eq, show (1 : ℝ) * omega 1 k₀ / 2 = sin (k₀ / 2) by unfold omega; ring,
    ← Real.cos_sq', Real.sqrt_sq hc.le]

end SeedCore.V5.B5Shapiro
