import SeedCore.V5.Green.B8DeltaMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Sharp local integrability exponent and exact ball integrals of the
Coulomb kernel. No single power is integrable over all of three-space.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set Metric

namespace SeedCore.V5.B8Delta

variable {p R : ℝ}

theorem green_radial_power (p : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (1 / (4 * π * r)) ^ p = (1 / (4 * π)) ^ p * r ^ (2 - p) := by
  rw [show 1 / (4 * π * r) = 1 / (4 * π) * r⁻¹ by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hr.le, Real.rpow_sub hr,
    Real.rpow_two]
  ring

theorem green_radial_integrable_iff {S : Set ℝ} (hS : MeasurableSet S) (hp : S ⊆ Ioi 0)
    (p : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ R3 - 1) • (1 / (4 * π * r)) ^ p) S ↔
      IntegrableOn (fun r ↦ r ^ (2 - p)) S := by
  have he : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ R3 - 1) • (1 / (4 * π * r)) ^ p)
      (fun r ↦ (1 / (4 * π)) ^ p * r ^ (2 - p)) S := by
    intro r hr
    simp only [show Module.finrank ℝ R3 = 3 by simp [R3], smul_eq_mul]
    exact green_radial_power p (hp hr)
  rw [integrableOn_congr_fun he hS]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)) _

theorem green_power_integrableOn_ball_iff (hR : 0 < R) (p : ℝ) :
    IntegrableOn (fun x ↦ green x ^ p) (ball (0 : R3) R) volume ↔ p < 3 := by
  unfold green
  rw [integrableOn_fun_norm_addHaar volume (f := fun r ↦ (1 / (4 * π * r)) ^ p),
    green_radial_integrable_iff measurableSet_Ioo (fun _ hx ↦ hx.1),
    intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith

theorem green_power_not_integrable (p : ℝ) :
    ¬ Integrable (fun x ↦ green x ^ p) volume := by
  intro hi
  have h₀ := (green_power_integrableOn_ball_iff one_pos p).mp hi.integrableOn
  unfold green at hi
  rw [integrable_fun_norm_addHaar volume (f := fun r ↦ (1 / (4 * π * r)) ^ p),
    green_radial_integrable_iff measurableSet_Ioi (Subset.refl _)] at hi
  have hTop := (integrableOn_Ioi_rpow_iff one_pos).mp (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  linarith

theorem green_not_integrable : ¬ Integrable green volume := by
  simpa only [Real.rpow_one] using green_power_not_integrable 1

theorem green_square_not_integrable : ¬ Integrable (fun x ↦ green x ^ 2) volume := by
  simpa only [Real.rpow_two] using green_power_not_integrable 2

theorem integral_radial_ball (R : ℝ) (f : ℝ → ℝ) :
    (∫ x in ball (0 : R3) R, f ‖x‖) = 4 * π * ∫ r in Ioo (0 : ℝ) R, r ^ 2 * f r := by
  have he : (ball (0 : R3) R).indicator (fun x ↦ f ‖x‖) =
      fun x ↦ (Iio R).indicator f ‖x‖ := by
    funext x
    simp [indicator]
  have hu : (fun r ↦ r ^ 2 * (Iio R).indicator f r) =
      (Iio R).indicator (fun r ↦ r ^ 2 * f r) := by
    funext r
    simp [indicator, mul_ite]
  rw [← integral_indicator measurableSet_ball, he, integral_radial, hu,
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]

theorem integral_green_power_ball (hR : 0 < R) (hp : p < 3) :
    (∫ x in ball (0 : R3) R, green x ^ p) =
      4 * π * ((1 / (4 * π)) ^ p * (R ^ (3 - p) / (3 - p))) := by
  unfold green
  rw [integral_radial_ball R (fun r ↦ (1 / (4 * π * r)) ^ p)]
  congr 1
  have he : EqOn (fun r : ℝ ↦ r ^ 2 * (1 / (4 * π * r)) ^ p)
      (fun r ↦ (1 / (4 * π)) ^ p * r ^ (2 - p)) (Ioo 0 R) :=
    fun _ hr ↦ green_radial_power p hr.1
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hR.le, integral_rpow (.inl (by linarith)),
    show 2 - p + 1 = 3 - p by ring, Real.zero_rpow (by linarith : 3 - p ≠ 0), sub_zero]

theorem integral_green_ball (hR : 0 < R) :
    (∫ x in ball (0 : R3) R, green x) = R ^ 2 / 2 := by
  have h := integral_green_power_ball hR (p := 1) (by norm_num)
  rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] at h
  simp only [Real.rpow_one] at h
  rw [h]
  field_simp

theorem integral_green_square_ball (hR : 0 < R) :
    (∫ x in ball (0 : R3) R, green x ^ 2) = R / (4 * π) := by
  have h := integral_green_power_ball hR (p := 2) (by norm_num)
  rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at h
  simp only [Real.rpow_two] at h
  rw [h]
  field_simp

end SeedCore.V5.B8Delta
