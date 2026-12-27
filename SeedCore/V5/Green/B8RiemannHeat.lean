import SeedCore.V5.Green.B8RiemannLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Exact heat representation on the infinite lattice

Time integration of the heat symbol is justified by absolute integrability
on the frequency-time product. The zero frequency has zero Lebesgue measure.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

def band : Set ℝ := Ico (-1 / 2) (1 / 2)

def osc (m z : ℝ) : ℂ := Complex.exp (↑(2 * π * m * z) * Complex.I)

def weight (t z : ℝ) : ℝ := Real.exp (-(4 * Real.sin (π * z) ^ 2) * t)

def axisHeat (t m : ℝ) : ℂ := ∫ z in band, osc m z * (weight t z : ℂ)

def heat (x : Site) (t : ℝ) : ℂ := ∏ i, axisHeat t (x i)

/-- The parameter a is the square root of the heat time. -/
def scaledHeat (a m : ℝ) : ℂ := (a : ℂ) * axisHeat (a ^ 2) m

def heatMode (x : Site) (ξ : Freq) (t : ℝ) : ℂ :=
  wave x ξ * (Real.exp (-symbol ξ * t) : ℂ)

theorem osc_norm (m z : ℝ) : ‖osc m z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem weight_pos (t z : ℝ) : 0 < weight t z := Real.exp_pos _

theorem heatMode_norm (x : Site) (ξ : Freq) (t : ℝ) :
    ‖heatMode x ξ t‖ = Real.exp (-symbol ξ * t) := by
  rw [heatMode, norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem heatMode_eq_prod (x : Site) (ξ : Freq) (t : ℝ) :
    heatMode x ξ t = ∏ i, osc (x i) (ξ i) * (weight t (ξ i) : ℂ) := by
  rw [heatMode, Finset.prod_mul_distrib]
  congr 1
  · unfold wave osc
    rw [← Complex.exp_sum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (ξ i), ← mul_assoc (2 * π) (x i : ℝ)]
  · unfold symbol weight
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]

theorem integral_heatMode (x : Site) (t : ℝ) :
    (∫ ξ in zone, heatMode x ξ t) = heat x t := by
  have hm : (volume.restrict zone : Measure Freq) =
      Measure.pi (fun _ : Fin 3 => (volume.restrict band : Measure ℝ)) :=
    Measure.restrict_pi_pi (fun _ => volume) (fun _ => band)
  simp_rw [heatMode_eq_prod]
  rw [hm]
  exact integral_fintype_prod_eq_prod (E := fun _ : Fin 3 => ℝ)
    (μ := fun _ => volume.restrict band) (fun i z => osc (x i) z * (weight t z : ℂ))

theorem heatMode_time_integrable (x : Site) {ξ : Freq} (h : 0 < symbol ξ) :
    IntegrableOn (heatMode x ξ) (Ioi 0) := by
  refine (integrable_norm_iff (Continuous.aestronglyMeasurable
    (show Continuous (heatMode x ξ) by unfold heatMode; fun_prop))).mp ?_
  simp_rw [heatMode_norm]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) _

theorem heatMode_time_integral (x : Site) {ξ : Freq} (h : 0 < symbol ξ) :
    (∫ t in Ioi 0, heatMode x ξ t) = mode x ξ := by
  unfold heatMode mode
  rw [integral_const_mul, integral_complex_ofReal, integral_exp_mul_Ioi (neg_lt_zero.mpr h),
    mul_zero, Real.exp_zero, neg_div_neg_eq, Complex.ofReal_div, Complex.ofReal_one,
    ← mul_div_assoc, mul_one]

theorem heatMode_prod_integrable (x : Site) :
    Integrable (Function.uncurry (heatMode x))
      ((volume.restrict zone).prod (volume.restrict (Ioi 0))) := by
  have hc : Continuous (Function.uncurry (heatMode x)) := by
    unfold Function.uncurry heatMode
    exact ((wave_continuous x).comp continuous_fst).mul
      (Complex.continuous_ofReal.comp
        ((((symbol_continuous.comp continuous_fst).neg).mul continuous_snd).rexp))
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_zone_nonzero] with ξ h
    exact heatMode_time_integrable x (symbol_pos h.1 h.2)
  · refine (Integrable.norm (mode_integrable x)).congr ?_
    filter_upwards [ae_zone_nonzero] with ξ h
    change ‖mode x ξ‖ = ∫ t in Ioi 0, ‖heatMode x ξ t‖
    simp_rw [heatMode_norm]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (symbol_pos h.1 h.2)),
      mul_zero, Real.exp_zero, neg_div_neg_eq, mode_norm]

theorem infiniteGreen_heat (x : Site) : infiniteGreen x = ∫ t in Ioi 0, heat x t := by
  calc
    infiniteGreen x = ∫ ξ in zone, ∫ t in Ioi 0, heatMode x ξ t := by
      refine integral_congr_ae ?_
      filter_upwards [ae_zone_nonzero] with ξ h
      exact (heatMode_time_integral x (symbol_pos h.1 h.2)).symm
    _ = ∫ t in Ioi 0, ∫ ξ in zone, heatMode x ξ t :=
      integral_integral_swap (heatMode_prod_integrable x)
    _ = ∫ t in Ioi 0, heat x t := by simp_rw [integral_heatMode]

/-- Substitution t = (r/s)². The factor r enters before time integration. -/
theorem rescale_time (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (∫ t in Ioi 0, f t) =
      ∫ s in Ioi 0, 2 * (↑(r / s) : ℂ) ^ 3 * f ((r / s) ^ 2) := by
  have h := integral_comp_mul_left_Ioi' f 0 (sq_pos_of_pos hr)
  rw [mul_zero] at h
  rw [← h, ← integral_comp_rpow_Ioi _ (show (-2 : ℝ) ≠ 0 by norm_num),
    ← integral_smul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hp := mem_Ioi.mp hs
  rw [show (-2 : ℝ) - 1 = -(↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le,
    Real.rpow_natCast, Real.rpow_neg hp.le, Real.rpow_two, abs_neg, abs_of_pos zero_lt_two,
    ← div_eq_mul_inv (r ^ 2) (s ^ 2), ← div_pow, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem infiniteGreen_scaled (x : Site) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * infiniteGreen x =
      ∫ s in Ioi 0, (2 : ℂ) * ∏ i, scaledHeat (r / s) (x i) := by
  rw [infiniteGreen_heat, rescale_time _ hr]
  simp only [scaledHeat, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, heat, mul_assoc]

/-!
## Periodic integration by parts on one frequency axis

The two boundary terms cancel at half-integer frequencies since the
displacement is integral. This is the source of the spatial decay bound.
-/

/-- Logarithmic derivative of the positive heat multiplier. -/
def slope (t z : ℝ) : ℝ := -4 * π * t * Real.sin (2 * π * z)

def weightD (t z : ℝ) : ℝ := slope t z * weight t z

def weightDD (t z : ℝ) : ℝ :=
  (-8 * π ^ 2 * t * Real.cos (2 * π * z) + slope t z ^ 2) * weight t z

def oscFactor (m : ℝ) : ℂ := ↑(2 * π * m) * Complex.I

theorem osc_hasDeriv (m z : ℝ) : HasDerivAt (osc m) (oscFactor m * osc m z) z := by
  have hd := ((((hasDerivAt_id' z).const_mul (2 * π * m)).ofReal_comp).mul_const Complex.I).cexp
  rw [mul_comm (oscFactor m)]
  simpa only [osc, oscFactor, mul_one] using! hd

theorem weight_cos (t z : ℝ) :
    weight t z = Real.exp (-(2 - 2 * Real.cos (2 * π * z)) * t) := by
  unfold weight
  rw [mul_assoc, Real.cos_two_mul_eq_one_sub]
  congr 1
  ring

theorem weight_hasDeriv (t z : ℝ) : HasDerivAt (weight t) (weightD t z) z := by
  have hd := (((((hasDerivAt_id' z).const_mul (2 * π)).cos.const_mul 2).const_sub 2).neg.mul_const t).exp
  rw [show weight t = fun u => Real.exp (-(2 - 2 * Real.cos (2 * π * u)) * t) from
    funext (weight_cos t)]
  convert! hd using 1
  rw [weightD, weight_cos, Pi.neg_apply]
  unfold slope
  ring

theorem slope_hasDeriv (t z : ℝ) :
    HasDerivAt (slope t) (-8 * π ^ 2 * t * Real.cos (2 * π * z)) z := by
  have hd := (((hasDerivAt_id' z).const_mul (2 * π)).sin.const_mul (-4 * π * t))
  convert! hd using 1
  ring

theorem weightD_hasDeriv (t z : ℝ) : HasDerivAt (weightD t) (weightDD t z) z := by
  convert! (slope_hasDeriv t z).mul (weight_hasDeriv t z) using 1
  unfold weightDD weightD
  ring

theorem osc_edge (m : ℤ) : osc m (1 / 2) = osc m (-1 / 2) := by
  unfold osc
  have he : (↑(2 * π * (m : ℝ) * (1 / 2)) : ℂ) * Complex.I =
      ↑(2 * π * (m : ℝ) * (-1 / 2)) * Complex.I + m * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem weight_edge (t : ℝ) : weight t (1 / 2) = weight t (-1 / 2) := by
  rw [weight_cos, weight_cos, neg_div, mul_neg, Real.cos_neg]

theorem weightD_edge (t : ℝ) : weightD t (1 / 2) = weightD t (-1 / 2) := by
  simp only [weightD, slope, show 2 * π * (1 / 2) = π by ring,
    show 2 * π * (-1 / 2) = -π by ring, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, zero_mul]

theorem band_fourier_deriv (m : ℤ) {f g : ℝ → ℝ} (hd : ∀ z, HasDerivAt f (g z) z)
    (hg : Continuous g) (he : f (1 / 2) = f (-1 / 2)) :
    (∫ z in band, osc m z * (g z : ℂ)) =
      -oscFactor m * ∫ z in band, osc m z * (f z : ℂ) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -(1 : ℝ) / 2) (b := 1 / 2)
    (u := osc m) (u' := fun z => oscFactor m * osc m z)
    (v := fun z => (f z : ℂ)) (v' := fun z => (g z : ℂ))
    (fun z _ => osc_hasDeriv m z) (fun z _ => (hd z).ofReal_comp)
    (Continuous.intervalIntegrable (by unfold osc; fun_prop) _ _)
    ((Complex.continuous_ofReal.comp hg).intervalIntegrable _ _)
  rw [osc_edge, he, sub_self, zero_sub] at h
  simp only [mul_assoc, intervalIntegral.integral_of_le (by norm_num : -(1 : ℝ) / 2 ≤ 1 / 2)] at h
  rw [integral_const_mul] at h
  simp only [band, integral_Ico_eq_integral_Ioc, neg_mul, h]

theorem axisHeat_second (m : ℤ) (t : ℝ) :
    (∫ z in band, osc m z * (weightDD t z : ℂ)) = oscFactor m ^ 2 * axisHeat t m := by
  rw [band_fourier_deriv m (weightD_hasDeriv t) (by unfold weightDD slope weight; fun_prop)
      (weightD_edge t),
    band_fourier_deriv m (weight_hasDeriv t) (by unfold weightD slope weight; fun_prop)
      (weight_edge t)]
  unfold axisHeat
  ring

theorem axisHeat_second_norm (m : ℤ) (t : ℝ) :
    ‖∫ z in band, osc m z * (weightDD t z : ℂ)‖ =
      4 * π ^ 2 * (m : ℝ) ^ 2 * ‖axisHeat t m‖ := by
  rw [axisHeat_second, norm_mul, norm_pow, oscFactor, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-!
## Uniform Gaussian majorants and two powers of spatial decay

The estimates hold for every a > 0. No relation between the heat scale
a and the integer displacement m is imposed.
-/

theorem band_abs {z : ℝ} (hz : z ∈ band) : |z| ≤ 1 / 2 := by
  obtain ⟨hl, hu⟩ := hz
  exact abs_le.mpr ⟨by linarith, hu.le⟩

theorem exp_linear_bound (u : ℝ) :
    u * Real.exp (-u) ≤ 2 * Real.exp (-u / 2) := by
  have hh : u ≤ 2 * Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  calc
    _ ≤ 2 * Real.exp (u / 2) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show u / 2 + -u = -u / 2 by ring]

theorem slope_sq_le (t z : ℝ) :
    slope t z ^ 2 ≤ 16 * π ^ 2 * t * (4 * Real.sin (π * z) ^ 2 * t) := by
  rw [slope, mul_assoc (2 : ℝ), Real.sin_two_mul]
  calc
    _ = (16 * π ^ 2 * t ^ 2 * (4 * Real.sin (π * z) ^ 2)) * Real.cos (π * z) ^ 2 := by
      ring
    _ ≤ (16 * π ^ 2 * t ^ 2 * (4 * Real.sin (π * z) ^ 2)) * 1 :=
      mul_le_mul_of_nonneg_left (Real.cos_sq_le_one _) (by positivity)
    _ = _ := by ring

theorem weightDD_le {t : ℝ} (ht : 0 ≤ t) (z : ℝ) :
    |weightDD t z| ≤ 40 * π ^ 2 * t * Real.exp (-(4 * Real.sin (π * z) ^ 2 * t) / 2) := by
  let u := 4 * Real.sin (π * z) ^ 2 * t
  have hu : 0 ≤ u := by unfold u; positivity
  have hw : weight t z = Real.exp (-u) := by rw [weight, neg_mul]
  have hw' : Real.exp (-u) ≤ Real.exp (-u / 2) := Real.exp_le_exp.mpr (by linarith)
  have hc : |-8 * π ^ 2 * t * Real.cos (2 * π * z)| ≤ 8 * π ^ 2 * t := by
    rw [abs_mul, show -8 * π ^ 2 * t = -(8 * π ^ 2 * t) by ring, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 8 * π ^ 2 * t)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hw'' : |slope t z ^ 2| ≤ 16 * π ^ 2 * t * u := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact slope_sq_le _ _
  rw [weightDD, abs_mul, abs_of_pos (weight_pos t z), hw]
  calc
    _ ≤ (8 * π ^ 2 * t + 16 * π ^ 2 * t * u) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hc hw'')) (Real.exp_pos _).le
    _ = 8 * π ^ 2 * t * Real.exp (-u) + 16 * π ^ 2 * t * (u * Real.exp (-u)) := by ring
    _ ≤ 8 * π ^ 2 * t * Real.exp (-u / 2) + 16 * π ^ 2 * t * (2 * Real.exp (-u / 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hw' (by positivity))
        (mul_le_mul_of_nonneg_left (exp_linear_bound u) (by positivity))
    _ = 40 * π ^ 2 * t * Real.exp (-u / 2) := by ring

theorem weight_le_gauss (a : ℝ) {z : ℝ} (hz : z ∈ band) :
    weight (a ^ 2) z ≤ Real.exp (-8 * (a * z) ^ 2) := by
  rw [weight, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_right (axis_lower (band_abs hz)) (sq_nonneg a)
  linarith [sq_nonneg (a * z)]

theorem weightDD_le_gauss (a : ℝ) {z : ℝ} (hz : z ∈ band) :
    |weightDD (a ^ 2) z| ≤ 40 * π ^ 2 * a ^ 2 * Real.exp (-8 * (a * z) ^ 2) := by
  refine (weightDD_le (sq_nonneg a) z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith [mul_le_mul_of_nonneg_right (axis_lower (band_abs hz)) (sq_nonneg a)]

theorem band_integral_bound {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C) (f : ℝ → ℂ)
    (hf : ∀ z ∈ band, ‖f z‖ ≤ C * Real.exp (-8 * (a * z) ^ 2)) :
    ‖∫ z in band, f z‖ ≤ C * a⁻¹ := by
  have hi := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 8 by norm_num)).comp_mul_left' ha.ne'
  have hg := hi.const_mul C
  have hs : Real.sqrt (π / 8) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [Real.pi_le_four])
  calc
    _ ≤ ∫ z in band, C * Real.exp (-8 * (a * z) ^ 2) := by
      refine norm_integral_le_of_norm_le hg.integrableOn ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet band from measurableSet_Ico)] with z hz
      exact hf z hz
    _ ≤ ∫ z, C * Real.exp (-8 * (a * z) ^ 2) :=
      setIntegral_le_integral hg (Eventually.of_forall fun _ => mul_nonneg hc (Real.exp_pos _).le)
    _ = C * (a⁻¹ * Real.sqrt (π / 8)) := by
      rw [integral_const_mul, Measure.integral_comp_mul_left
        (fun z : ℝ => Real.exp (-8 * z ^ 2)) a, integral_gaussian,
        abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hs) hc

theorem scaledHeat_norm {a : ℝ} (ha : 0 < a) (m : ℝ) : ‖scaledHeat a m‖ ≤ 1 := by
  have hi : ‖axisHeat (a ^ 2) m‖ ≤ 1 * a⁻¹ := by
    refine band_integral_bound ha zero_le_one _ fun z hz => ?_
    rw [norm_mul, osc_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
    exact mul_le_mul_of_nonneg_left (weight_le_gauss a hz) zero_le_one
  rw [scaledHeat, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left hi ha.le).trans_eq (by rw [one_mul, mul_inv_cancel₀ ha.ne'])

theorem scaledHeat_decay {a : ℝ} (ha : 0 < a) (m : ℤ) :
    ((m : ℝ) / a) ^ 2 * ‖scaledHeat a m‖ ≤ 10 := by
  have hi : ‖∫ z in band, osc m z * (weightDD (a ^ 2) z : ℂ)‖ ≤
      40 * π ^ 2 * a ^ 2 * a⁻¹ := by
    refine band_integral_bound ha (by positivity) _ fun z hz => ?_
    rw [norm_mul, osc_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact weightDD_le_gauss a hz
  rw [axisHeat_second_norm] at hi
  rw [scaledHeat, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * π ^ 2 * a)
  calc
    _ = 4 * π ^ 2 * (m : ℝ) ^ 2 * ‖axisHeat (a ^ 2) m‖ := by field_simp
    _ ≤ _ := hi.trans_eq (by field_simp; ring)

end SeedCore.V5.B8Riemann

end
