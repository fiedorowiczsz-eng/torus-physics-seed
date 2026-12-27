import SeedCore.V5.Optics.B5BendIncident
import SeedCore.V5.Optics.B5BendEscape
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Closed form for the ray of the first-order SEED index

Write k=(1+γ)M and e=k/b. The exact ray scatters for b>k. Its optical
radius is affine. The signed, unwrapped angle is given by an elementary
arctangent for every 0≤e<1. The error after the quadratic term has a
two-sided bound, which also determines the cubic coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend.Weak

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_BargmannCounterexampleAndOpticsLink

variable {γ M b : ℝ}

theorem affine (γ M : ℝ) {r : ℝ} (hr : 0 < r) :
    opticalRadius (weakOpticalIndex γ M) r = r + (1 + γ) * M := by
  rw [opticalRadius, weakOpticalIndex, mul_add, mul_one, mul_div_cancel₀ _ hr.ne']

theorem slope_one (γ M : ℝ) {r : ℝ} (hr : 0 < r) :
    slope (weakOpticalIndex γ M) (weakGradient γ M) r = 1 := by
  unfold slope weakOpticalIndex weakGradient
  field_simp
  ring

def branch (hk : 0 ≤ (1 + γ) * M) (hb : (1 + γ) * M < b) :
    Outer (weakOpticalIndex γ M) (weakGradient γ M) b where
  cut := (b - (1 + γ) * M) / 2
  lo := 1
  hi := 1 + (1 + γ) * M / ((b - (1 + γ) * M) / 2)
  hb := hk.trans_lt hb
  hcut := half_pos (sub_pos.mpr hb)
  hlo := zero_lt_one
  deriv := by
    intro r hr
    have hp := (half_pos (sub_pos.mpr hb)).trans_le hr
    have h := (hasDerivAt_const r ((1 + γ) * M)).div (hasDerivAt_id r) hp.ne'
    refine (h.const_add 1).congr_deriv ?_
    simp only [id_eq, weakGradient, zero_mul, mul_one, zero_sub]
  cont := by
    intro r hr
    have hp := (half_pos (sub_pos.mpr hb)).trans_le hr
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hp.ne')).continuousWithinAt
  indexBounds := by
    intro r hr
    have hp := half_pos (sub_pos.mpr hb)
    exact ⟨le_add_of_nonneg_right (div_nonneg hk (hp.le.trans hr)),
      by unfold weakOpticalIndex; linarith [div_le_div_of_nonneg_left hk hp hr]⟩
  slopeBounds := by
    intro r hr
    have hp := half_pos (sub_pos.mpr hb)
    rw [slope_one γ M (hp.trans_le hr)]
    exact ⟨le_rfl, le_add_of_nonneg_right (div_nonneg hk hp.le)⟩
  edge := by
    rw [affine γ M (half_pos (sub_pos.mpr hb))]
    linarith

theorem scattering_iff (hk : 0 ≤ (1 + γ) * M) (hb : 0 < b) :
    Nonempty (Escape (weakOpticalIndex γ M) (weakGradient γ M) 0 b) ↔ (1 + γ) * M < b := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨s, hs⟩ := P.reaches_barrier
    have hp : 0 < P.r s := P.exterior s
    rw [affine γ M hp] at hs
    nlinarith
  · intro h
    exact (branch hk h).scattering_exists (branch hk h).hcut.le

variable (E : Outer (weakOpticalIndex γ M) (weakGradient γ M) b)

theorem radius_eq (q : ℝ) : E.radius q = b * scale q - (1 + γ) * M := by
  have h := E.radial_eq q
  rw [affine γ M (E.radius_pos q)] at h
  linarith

theorem turn_eq : E.radius 0 = b - (1 + γ) * M := by
  rw [radius_eq, scale_zero, mul_one]

theorem kernel_eq (q : ℝ) :
    E.kernel q = weight q * (((1 + γ) * M / b) / (scale q - (1 + γ) * M / b)) := by
  have h : E.gain q = (1 + γ) * M / E.radius q := by
    have he := E.gain_add_one q
    rw [slope_one γ M (E.radius_pos q), div_one, weakOpticalIndex] at he
    linarith
  have hi : scale q - (1 + γ) * M / b = (b * scale q - (1 + γ) * M) / b := by
    rw [sub_div, mul_div_cancel_left₀ _ E.hb.ne']
  rw [Outer.kernel, h, radius_eq, hi, div_div_div_cancel_right₀ E.hb.ne']

def longitudinal (q : ℝ) : ℝ := q / scale q

theorem longitudinal_deriv (q : ℝ) :
    HasDerivAt longitudinal (weight q / scale q) q := by
  refine ((hasDerivAt_id q).div (scale_deriv q) (scale_pos q).ne').congr_deriv ?_
  rw [weight_eq, id_eq]
  field_simp [(scale_pos q).ne']
  linarith [scale_sq q]

theorem longitudinal_bot : Tendsto longitudinal atBot (𝓝 (-1)) := by
  have hu : Tendsto (fun t => 1 / scale t ^ 2) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp scale_bot)
  have h : Tendsto (fun t => longitudinal t + 1) atBot (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hu ?_ ?_
    · filter_upwards [eventually_le_atBot 0] with t ht using (scale_tail ht).1
    · filter_upwards [eventually_le_atBot 0] with t ht using (scale_tail ht).2
  simpa using h.sub_const 1

theorem longitudinal_top : Tendsto longitudinal atTop (𝓝 1) := by
  simpa only [longitudinal, Function.comp_def, scale_neg, neg_div, neg_neg] using!
    (longitudinal_bot.comp tendsto_neg_atTop_atBot).neg

def halfCoord (q : ℝ) : ℝ := q / (scale q + 1)

theorem halfCoord_deriv (q : ℝ) :
    HasDerivAt halfCoord (1 / (scale q * (scale q + 1))) q := by
  have h := scale_pos q
  refine ((hasDerivAt_id q).div ((scale_deriv q).add_const 1) (by positivity)).congr_deriv ?_
  rw [id_eq]
  field_simp
  linarith [scale_sq q]

theorem halfCoord_bot : Tendsto halfCoord atBot (𝓝 (-1)) := by
  have hi : Tendsto (fun q => 1 / scale q) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale_bot
  have h := longitudinal_bot.div (hi.const_add 1) (by norm_num)
  rw [add_zero, div_one] at h
  refine h.congr fun q => ?_
  change q / scale q / (1 + 1 / scale q) = q / (scale q + 1)
  have := scale_pos q
  field_simp

theorem halfCoord_top : Tendsto halfCoord atTop (𝓝 1) := by
  simpa only [halfCoord, Function.comp_def, scale_neg, neg_div, neg_neg] using!
    (halfCoord_bot.comp tendsto_neg_atTop_atBot).neg

def factor (e : ℝ) : ℝ := √((1 + e) / (1 - e))
def primitive (e q : ℝ) : ℝ :=
  (2 / ((1 - e) * factor e)) * arctan (factor e * halfCoord q)

theorem primitive_deriv {e : ℝ} (he : 0 ≤ e) (h : e < 1) (q : ℝ) :
    HasDerivAt (primitive e) (1 / (scale q * (scale q - e))) q := by
  have hs := scale_pos q
  have hd := sub_pos.mpr h
  have hx := sub_pos.mpr (h.trans_le (one_le_scale q))
  have hl : 0 < factor e := Real.sqrt_pos.mpr (by positivity)
  have hk : factor e ^ 2 * (1 - e) = 1 + e := by
    rw [factor, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hd.ne']
  have hi : ((scale q + 1) ^ 2 + factor e ^ 2 * q ^ 2) * (1 - e) =
      2 * (scale q + 1) * (scale q - e) := by
    linear_combination q ^ 2 * hk - (1 + e) * scale_sq q
  refine (((halfCoord_deriv q).const_mul (factor e)).arctan.const_mul
    (2 / ((1 - e) * factor e))).congr_deriv ?_
  unfold halfCoord
  field_simp
  linarith

/-- Elementary formula on the full scattering interval. -/
theorem closed_form (hk : 0 ≤ (1 + γ) * M) (hb : (1 + γ) * M < b) (P : Ray E) :
    let e := (1 + γ) * M / b
    (∫ s, P.rate s) = 4 / ((1 - e) * factor e) * arctan (factor e) - π := by
  intro e
  have he : 0 ≤ e := div_nonneg hk E.hb.le
  have he' : e < 1 := (div_lt_one E.hb).mpr hb
  have hd (q : ℝ) : HasDerivAt (primitive e) (E.kernel q + weight q) q := by
    refine (primitive_deriv he he' q).congr_deriv ?_
    rw [kernel_eq, weight_eq]
    change 1 / (scale q * (scale q - e)) =
      1 / scale q ^ 2 * (e / (scale q - e)) + 1 / scale q ^ 2
    have hs := scale_pos q
    have hx := sub_pos.mpr (he'.trans_le (one_le_scale q))
    field_simp
    ring
  have ha := ((Real.continuous_arctan.tendsto _).comp
    (halfCoord_bot.const_mul (factor e))).const_mul (2 / ((1 - e) * factor e))
  have hz := ((Real.continuous_arctan.tendsto _).comp
    (halfCoord_top.const_mul (factor e))).const_mul (2 / ((1 - e) * factor e))
  have h := integral_of_hasDerivAt_of_tendsto hd (E.kernel_integrable.add weight_int) ha hz
  rw [integral_add E.kernel_integrable weight_int, weight_integral, mul_neg_one, mul_one,
    Real.arctan_neg] at h
  rw [P.rotation_integral.2, Outer.angle]
  exact (eq_sub_of_add_eq h).trans (by ring)

def thirdDensity (q : ℝ) : ℝ := weight q ^ 2 / scale q

theorem third_int : Integrable thirdDensity := by
  have hs : Continuous scale :=
    continuous_iff_continuousAt.mpr fun q => (scale_deriv q).continuousAt
  have hc : Continuous thirdDensity := by
    unfold thirdDensity
    simp_rw [weight_eq]
    exact ((continuous_const.div (hs.pow 2) (fun q => (sq_pos_of_pos (scale_pos q)).ne')).pow 2).div
      hs (fun q => (scale_pos q).ne')
  refine weight_sq_int.mono' hc.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, thirdDensity, abs_of_nonneg (div_nonneg (sq_nonneg _) (scale_pos _).le)]
  exact div_le_self (sq_nonneg _) (one_le_scale _)

theorem third_integral : (∫ q, thirdDensity q) = 4 / 3 := by
  let F := fun q => longitudinal q - longitudinal q ^ 3 / 3
  have hd (q : ℝ) : HasDerivAt F (thirdDensity q) q := by
    have h := longitudinal_deriv q
    refine (h.sub ((h.pow 3).div_const 3)).congr_deriv ?_
    rw [thirdDensity, longitudinal, weight_eq]
    norm_num
    field_simp [(scale_pos q).ne']
    linarith [scale_sq q]
  have h := integral_of_hasDerivAt_of_tendsto hd third_int
    (longitudinal_bot.sub ((longitudinal_bot.pow 3).div_const 3))
    (longitudinal_top.sub ((longitudinal_top.pow 3).div_const 3))
  norm_num at h
  exact h

theorem pointwise (hk : 0 ≤ (1 + γ) * M) (hb : (1 + γ) * M < b) (q : ℝ) :
    let e := (1 + γ) * M / b
    let r := E.kernel q - profile 1 1 e q
    e ^ 3 * thirdDensity q ≤ r ∧ r ≤ e ^ 3 / (1 - e) * thirdDensity q := by
  intro e r
  have he : 0 ≤ e := div_nonneg hk E.hb.le
  have he' : e < 1 := (div_lt_one E.hb).mpr hb
  have hs := scale_pos q
  have hu := sub_pos.mpr (he'.trans_le (one_le_scale q))
  have hi : r = e ^ 3 * thirdDensity q * (scale q / (scale q - e)) := by
    unfold r
    rw [kernel_eq, profile_eq, thirdDensity, weight_eq]
    change 1 / scale q ^ 2 * (e / (scale q - e)) -
      1 / scale q ^ 2 * (1 * (e / scale q) + 1 * (e / scale q) ^ 2) =
      e ^ 3 * ((1 / scale q ^ 2) ^ 2 / scale q) * (scale q / (scale q - e))
    field_simp
    ring
  have hp : 0 ≤ e ^ 3 * thirdDensity q := by unfold thirdDensity; positivity
  rw [hi]
  refine ⟨le_mul_of_one_le_right hp ((one_le_div hu).mpr (by linarith)), ?_⟩
  rw [show e ^ 3 / (1 - e) * thirdDensity q = e ^ 3 * thirdDensity q * (1 / (1 - e)) by ring]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [div_le_div_iff₀ hu (sub_pos.mpr he')]
  nlinarith [mul_le_mul_of_nonneg_left (one_le_scale q) he]

/-- Sharp third coefficient and explicit error bounds valid up to the
capture threshold. Here the Born integral is exactly 2e. -/
theorem remainder (hk : 0 ≤ (1 + γ) * M) (hb : (1 + γ) * M < b) (P : Ray E) :
    let e := (1 + γ) * M / b
    let R := (∫ s, P.rate s) - ((∫ x, deflectionIntegrand γ M b x) + π / 2 * e ^ 2)
    4 / 3 * e ^ 3 ≤ R ∧ R ≤ 4 / 3 * e ^ 3 / (1 - e) := by
  intro e R
  have he : R = ∫ q, E.kernel q - profile 1 1 e q := by
    unfold R
    rw [P.rotation_integral.2, deflection_integral_univ γ M E.hb,
      integral_sub E.kernel_integrable (profile_int 1 1 e), profile_integral]
    unfold e expansion Outer.angle
    ring
  have hf := E.kernel_integrable.sub (profile_int 1 1 e)
  have h₁ := integral_mono (third_int.const_mul (e ^ 3)) hf (fun q => (pointwise E hk hb q).1)
  have h₂ := integral_mono hf (third_int.const_mul (e ^ 3 / (1 - e)))
    (fun q => (pointwise E hk hb q).2)
  rw [integral_const_mul, third_integral] at h₁ h₂
  rw [he]
  exact ⟨(by ring : 4 / 3 * e ^ 3 = e ^ 3 * (4 / 3)).trans_le h₁, h₂.trans_eq (by ring)⟩

theorem normalized (γ M : ℝ) : Tendsto (weakOpticalIndex γ M) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => (1 + γ) * M / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [add_zero] using! h.const_add 1

end SeedCore.V5.B5Bend.Weak
