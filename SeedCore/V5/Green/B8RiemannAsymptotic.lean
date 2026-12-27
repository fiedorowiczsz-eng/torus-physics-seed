import SeedCore.V5.Green.B8RiemannHeat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Rescaled heat kernel and its Gaussian limit

The error bound holds uniformly in the oscillation parameter. In particular
the direction of the lattice point may vary with its distance to the origin.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

def gaussRate : ℝ := 4 * π ^ 2

def gaussMass : ℝ := Real.sqrt (π / gaussRate)

def gauss (y : ℝ) : ℝ := Real.exp (-gaussRate * y ^ 2)

def gaussFT (d : ℝ) : ℂ := ↑(gaussMass * Real.exp (-(d ^ 2) / 4))

def scaledWeight (a y : ℝ) : ℝ := band.indicator (weight (a ^ 2)) (y / a)

def localError (a : ℝ) : ℝ := ∫ y : ℝ, |scaledWeight a y - gauss y|

theorem gaussRate_pos : 0 < gaussRate := by unfold gaussRate; positivity

theorem gaussMass_sq : gaussMass ^ 2 = 1 / (4 * π) := by
  rw [gaussMass, Real.sq_sqrt (div_nonneg Real.pi_pos.le gaussRate_pos.le), gaussRate]
  field_simp

theorem gaussFT_norm (d : ℝ) : ‖gaussFT d‖ ≤ 1 := by
  have hc : gaussMass ≤ 1 := by
    refine Real.sqrt_le_one.mpr ((div_le_iff₀ gaussRate_pos).mpr ?_)
    unfold gaussRate
    nlinarith [Real.two_le_pi]
  have hm : 0 ≤ gaussMass := Real.sqrt_nonneg _
  rw [gaussFT, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hm (Real.exp_pos _).le)]
  exact (mul_le_of_le_one_right hm (Real.exp_le_one_iff.mpr
    (by linarith [sq_nonneg d]))).trans hc

theorem gauss_integral : (∫ y : ℝ, (gauss y : ℂ)) = (gaussMass : ℂ) := by
  rw [integral_complex_ofReal, gaussMass, ← integral_gaussian]
  rfl

theorem gauss_as_cexp (y : ℝ) :
    (gauss y : ℂ) = Complex.exp (-(gaussRate : ℂ) * (y : ℂ) ^ 2) := by
  simp only [gauss, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]

theorem gauss_fourier (d : ℝ) :
    (∫ y : ℝ, osc d y * (gauss y : ℂ)) = gaussFT d := by
  have hb : 0 < (gaussRate : ℂ).re := gaussRate_pos
  have hc : ((π : ℂ) / gaussRate) ^ (1 / 2 : ℂ) = (gaussMass : ℂ) := by
    have hh := fourierIntegral_gaussian hb 0
    simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul, zero_pow (by decide : 2 ≠ 0),
      neg_zero, zero_div, mul_one] at hh
    rw [← hh, ← gauss_integral]
    exact integral_congr_ae (Eventually.of_forall fun y => (gauss_as_cexp y).symm)
  have he : -(↑(2 * π * d) : ℂ) ^ 2 / (4 * (gaussRate : ℂ)) = ↑(-(d ^ 2) / 4 : ℝ) := by
    unfold gaussRate
    push_cast
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  have ho (y : ℝ) : osc d y = Complex.exp (Complex.I * ↑(2 * π * d) * y) := by
    unfold osc
    rw [Complex.ofReal_mul, mul_comm _ Complex.I, ← mul_assoc Complex.I]
  refine (integral_congr_ae (Eventually.of_forall fun y =>
    congrArg₂ (· * ·) (ho y) (gauss_as_cexp y))).trans ?_
  rw [fourierIntegral_gaussian hb, hc, he, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rfl

theorem scaledWeight_measurable (a : ℝ) : Measurable (scaledWeight a) := by
  exact ((show Measurable (weight (a ^ 2)) by unfold weight; fun_prop).indicator
    (show MeasurableSet band from measurableSet_Ico)).comp (measurable_id.div_const a)

theorem scaledWeight_nonneg (a y : ℝ) : 0 ≤ scaledWeight a y :=
  Set.indicator_nonneg (fun z _ => (weight_pos (a ^ 2) z).le) _

theorem scaledWeight_bound {a : ℝ} (ha : 0 < a) (y : ℝ) :
    scaledWeight a y ≤ Real.exp (-8 * y ^ 2) := by
  unfold scaledWeight
  by_cases hy : y / a ∈ band
  · rw [Set.indicator_of_mem hy]
    simpa only [mul_div_cancel₀ _ ha.ne'] using weight_le_gauss a hy
  · rw [Set.indicator_of_notMem hy]
    exact (Real.exp_pos _).le

theorem scaledWeight_integrable {a : ℝ} (ha : 0 < a) : Integrable (scaledWeight a) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq (show (0 : ℝ) < 8 by norm_num))
    (scaledWeight_measurable a).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (scaledWeight_nonneg _ _)]
  exact scaledWeight_bound ha y

theorem scaledWeight_sinc {a : ℝ} (ha : 0 < a) (y : ℝ) (hy : y / a ∈ band) :
    scaledWeight a y = Real.exp (-gaussRate * y ^ 2 * Real.sinc (π * (y / a)) ^ 2) := by
  rw [scaledWeight, Set.indicator_of_mem hy, weight, gaussRate]
  by_cases h : y = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (div_ne_zero h ha.ne'))]
  congr 1
  field_simp

theorem scaledWeight_tendsto (y : ℝ) :
    Tendsto (fun a => scaledWeight a y) atTop (𝓝 (gauss y)) := by
  have h : Tendsto (fun a : ℝ => y / a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he : ∀ᶠ a : ℝ in atTop, y / a ∈ band := by
    exact h.eventually (Ico_mem_nhds (by norm_num) (by norm_num))
  have hs : Tendsto (fun a : ℝ => Real.sinc (π * (y / a))) atTop (𝓝 1) := by
    simpa only [mul_zero, Real.sinc_zero, Function.comp_def] using
      (Real.continuous_sinc.tendsto _).comp (h.const_mul π)
  have ht := ((hs.pow 2).const_mul (-gaussRate * y ^ 2)).rexp
  rw [one_pow, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0, he] with a ha hy
  exact (scaledWeight_sinc ha y hy).symm

theorem localError_tendsto : Tendsto localError atTop (𝓝 0) := by
  have h : Tendsto localError atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    unfold localError
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => Real.exp (-8 * y ^ 2) + gauss y) (Eventually.of_forall fun a => ?_) ?_
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 8)).add
        (integrable_exp_neg_mul_sq gaussRate_pos)) ?_
    · have hm := (scaledWeight_measurable a).sub (show Measurable gauss by unfold gauss; fun_prop)
      exact (continuous_abs.measurable.comp hm).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with a ha
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (scaledWeight_nonneg _ _), abs_of_pos (show 0 < gauss y from Real.exp_pos _)]
      exact add_le_add (scaledWeight_bound ha y) le_rfl
    · refine Eventually.of_forall fun y => ?_
      simpa only [sub_self, abs_zero] using ((scaledWeight_tendsto y).sub_const (gauss y)).abs
  simpa only [integral_zero] using h

theorem scaledHeat_integral {a : ℝ} (ha : 0 < a) (m : ℝ) :
    scaledHeat a m = ∫ y : ℝ, osc (m / a) y * (scaledWeight a y : ℂ) := by
  have he := Measure.integral_comp_div
    (band.indicator fun z => osc m z * (weight (a ^ 2) z : ℂ)) a
  rw [abs_of_pos ha, Complex.real_smul, integral_indicator (show MeasurableSet band
    from measurableSet_Ico)] at he
  refine he.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  unfold scaledWeight
  by_cases hy : y / a ∈ band
  · simp only [Set.indicator_of_mem hy]
    rw [osc, osc, show 2 * π * m * (y / a) = 2 * π * (m / a) * y by ring]
  · simp only [Set.indicator_of_notMem hy, Complex.ofReal_zero, mul_zero]

theorem osc_integrable (d : ℝ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable fun y => osc d y * (f y : ℂ) := by
  have hm : Measurable (osc d) := by unfold osc; fun_prop
  refine Integrable.mono' hf.norm (hm.aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun y => by rw [norm_mul, osc_norm, one_mul, Complex.norm_real]

theorem scaledHeat_error {a : ℝ} (ha : 0 < a) (m : ℝ) :
    ‖scaledHeat a m - gaussFT (m / a)‖ ≤ localError a := by
  have hi : Integrable gauss volume := by
    unfold gauss
    exact integrable_exp_neg_mul_sq gaussRate_pos
  rw [scaledHeat_integral ha, ← gauss_fourier, ← integral_sub
    (osc_integrable _ (scaledWeight_integrable ha))
    (osc_integrable _ hi)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ‖osc (m / a) y * (scaledWeight a y : ℂ) - osc (m / a) y * (gauss y : ℂ)‖ =
    |scaledWeight a y - gauss y|
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, osc_norm, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-!
## Far-field asymptotic on the infinite lattice

The distance in the answer is Euclidean. The estimate on each heat factor
allows the direction to change arbitrarily. The infinite-volume limit has
already been taken before the distance tends to infinity.
-/

/-- Euclidean lattice distance in units of one lattice spacing. -/
def radius (x : Site) : ℝ := Real.sqrt (∑ i, (x i : ℝ) ^ 2)

def heatProfile (x : Site) (s : ℝ) : ℂ := ∏ i, scaledHeat (radius x / s) (x i)

def gaussProfile (s : ℝ) : ℂ := ↑(gaussMass ^ 3 * Real.exp (-(1 / 4) * s ^ 2))

theorem radius_sq (x : Site) : radius x ^ 2 = ∑ i, (x i : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem direction_sq_sum (x : Site) (hx : 0 < radius x) {s : ℝ} (hs : 0 < s) :
    (∑ i, ((x i : ℝ) / (radius x / s)) ^ 2) = s ^ 2 := by
  simp only [div_pow, ← Finset.sum_div, ← radius_sq]
  field_simp

theorem gaussProfile_prod (x : Site) (hx : 0 < radius x) {s : ℝ} (hs : 0 < s) :
    gaussProfile s = ∏ i, gaussFT ((x i : ℝ) / (radius x / s)) := by
  simp only [gaussProfile, gaussFT, ← Complex.ofReal_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, direction_sq_sum x hx hs]
  rw [show -(1 / 4 : ℝ) * s ^ 2 = -(s ^ 2) / 4 by ring]

theorem prod_norm_one {f : Fin 3 → ℂ} (s : Finset (Fin 3)) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 :=
  (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hf i))

theorem prod_difference_bound {f g : Fin 3 → ℂ} (s : Finset (Fin 3)) {d : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) (hd : ∀ i, ‖f i - g i‖ ≤ d) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ d]
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (prod_norm_one s hf)).trans (hd i)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih

theorem heatProfile_error (x : Site) (hx : 0 < radius x) {s : ℝ} (hs : 0 < s) :
    ‖heatProfile x s - gaussProfile s‖ ≤ 3 * localError (radius x / s) := by
  rw [gaussProfile_prod x hx hs, heatProfile]
  have ha := div_pos hx hs
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using
    prod_difference_bound (f := fun i => scaledHeat (radius x / s) (x i))
      (g := fun i => gaussFT ((x i : ℝ) / (radius x / s))) Finset.univ
      (fun i => scaledHeat_norm ha _) (fun i => gaussFT_norm _)
      (fun i => scaledHeat_error ha _)

theorem heatProfile_bound (x : Site) (hx : 0 < radius x) {s : ℝ} (hs : 0 < s) :
    ‖heatProfile x s‖ ≤ 31 * (1 + s ^ 2)⁻¹ := by
  have ha := div_pos hx hs
  let f (i : Fin 3) := scaledHeat (radius x / s) (x i)
  have hf (i : Fin 3) : ‖f i‖ ≤ 1 := scaledHeat_norm ha _
  have hu : ‖heatProfile x s‖ ≤ 1 := prod_norm_one Finset.univ hf
  have hv : s ^ 2 * ‖heatProfile x s‖ ≤ 30 := by
    rw [← direction_sq_sum x hx hs, Finset.sum_mul]
    calc
      _ ≤ ∑ _ : Fin 3, (10 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hh : ‖heatProfile x s‖ ≤ ‖f i‖ := by
          change ‖∏ j, f j‖ ≤ ‖f i‖
          rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (prod_norm_one _ hf)
        exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans (scaledHeat_decay ha (x i))
      _ = 30 := by norm_num
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

theorem scaledHeat_measurable (m : ℝ) : Measurable (fun a => scaledHeat a m) := by
  have hc : Continuous (fun p : ℝ × ℝ => osc m p.2 * (weight (p.1 ^ 2) p.2 : ℂ)) := by
    unfold osc weight
    fun_prop
  exact Complex.continuous_ofReal.measurable.mul
    (hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict band)).measurable

theorem heatProfile_measurable (x : Site) : Measurable (heatProfile x) := by
  have hm (i : Fin 3) : Measurable (fun s => scaledHeat (radius x / s) (x i)) :=
    (scaledHeat_measurable _).comp (measurable_const.div measurable_id)
  unfold heatProfile
  simp only [Fin.prod_univ_three]
  exact ((hm 0).mul (hm 1)).mul (hm 2)

theorem heatProfile_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x => heatProfile x s) (comap radius atTop) (𝓝 (gaussProfile s)) := by
  have ht : Tendsto radius (comap radius atTop) atTop := tendsto_comap
  have h := (localError_tendsto.comp (ht.atTop_div_const hs)).const_mul 3
  rw [mul_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
  exact heatProfile_error x hx hs

theorem integral_gaussProfile :
    (2 : ℂ) * (∫ s in Ioi 0, gaussProfile s) = 1 / (4 * (π : ℂ)) := by
  have hc : gaussMass * Real.sqrt (π / (1 / 4)) = 1 := by
    rw [gaussMass, ← Real.sqrt_mul (div_nonneg Real.pi_pos.le gaussRate_pos.le), gaussRate,
      show π / (4 * π ^ 2) * (π / (1 / 4)) = 1 by field_simp, Real.sqrt_one]
  unfold gaussProfile
  rw [integral_complex_ofReal, integral_const_mul, integral_gaussian_Ioi]
  have he : 2 * (gaussMass ^ 3 * (Real.sqrt (π / (1 / 4)) / 2)) = 1 / (4 * π) := by
    calc
      _ = gaussMass ^ 2 * (gaussMass * Real.sqrt (π / (1 / 4))) := by ring
      _ = _ := by rw [hc, mul_one, gaussMass_sq]
  exact_mod_cast he

/-- Full multivariate far field. The filter lets the Euclidean radius go to
infinity and places no restriction on the direction. -/
theorem infiniteGreen_farField :
    Tendsto (fun x => (radius x : ℂ) * infiniteGreen x)
      (comap radius atTop) (𝓝 (1 / (4 * (π : ℂ)))) := by
  have ht : Tendsto radius (comap radius atTop) atTop := tendsto_comap
  have hh : Tendsto (fun x => ∫ s in Ioi 0, heatProfile x s)
      (comap radius atTop) (𝓝 (∫ s in Ioi 0, gaussProfile s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => 31 * (1 + s ^ 2)⁻¹)
      (Eventually.of_forall fun x => (heatProfile_measurable x).aestronglyMeasurable) ?_
      ((integrable_inv_one_add_sq.const_mul 31).integrableOn) ?_
    · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
      exact heatProfile_bound x hx (mem_Ioi.mp hs)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
      exact heatProfile_tendsto (mem_Ioi.mp hs)
  rw [← integral_gaussProfile]
  refine (hh.const_mul 2).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
  rw [← integral_const_mul, infiniteGreen_scaled x hx]
  rfl

/-- Relative-error form, G(x) / (1/(4π|x|)) → 1. -/
theorem infiniteGreen_ratio :
    Tendsto (fun x => infiniteGreen x / (1 / (4 * (π : ℂ) * radius x)))
      (comap radius atTop) (𝓝 1) := by
  have h := infiniteGreen_farField.const_mul (4 * (π : ℂ))
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_one_div_cancel (mul_ne_zero (by norm_num) hp)] at h
  exact h.congr fun x => by rw [div_div_eq_mul_div, div_one]; ring

end SeedCore.V5.B8Riemann

end
