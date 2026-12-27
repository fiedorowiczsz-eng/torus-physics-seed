import SeedCore.V5.Optics.B5BendGeometry
import SeedCore.V5.Optics.B5BendResults
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

set_option autoImplicit false

/-!
# Tails of the measured angle and identification with the principal angle

The angular tail is controlled by an integrable derivative. In the weak-field
region the measured total rotation has magnitude less than a right angle.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology

theorem scale_bot : Tendsto scale atBot atTop := by
  refine tendsto_atTop_mono (f := fun q : ℝ => -q) (fun q => ?_) tendsto_neg_atBot_atTop
  nlinarith [scale_pos q, scale_sq q]

theorem scale_tail {q : ℝ} (hq : q ≤ 0) :
    0 ≤ q / scale q + 1 ∧ q / scale q + 1 ≤ 1 / scale q ^ 2 := by
  have hs := scale_pos q
  have h : 0 ≤ q + scale q := by nlinarith [scale_sq q]
  constructor
  · field_simp
    linarith
  · field_simp
    nlinarith [scale_sq q, mul_nonpos_of_nonpos_of_nonneg hq h]

theorem first_tail (q : ℝ) :
    (∫ t in Iic q, weight t / scale t) = q / scale q + 1 := by
  have hd (t : ℝ) : HasDerivAt (fun x => x / scale x) (weight t / scale t) t := by
    refine ((hasDerivAt_id t).div (scale_deriv t) (scale_pos t).ne').congr_deriv ?_
    rw [weight_eq, id_eq]
    field_simp [(scale_pos t).ne']
    linarith [scale_sq t]
  have hbot : Tendsto (fun t => t / scale t) atBot (𝓝 (-1)) := by
    have hu : Tendsto (fun t => 1 / scale t ^ 2) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp scale_bot)
    have h : Tendsto (fun t => t / scale t + 1) atBot (𝓝 0) := by
      refine tendsto_const_nhds.squeeze' hu ?_ ?_
      · filter_upwards [eventually_le_atBot 0] with t ht using (scale_tail ht).1
      · filter_upwards [eventually_le_atBot 0] with t ht using (scale_tail ht).2
    simpa using h.sub_const 1
  simpa only [sub_neg_eq_add] using
    integral_Iic_of_hasDerivAt_of_tendsto' (a := q) (fun t _ => hd t)
      first_moment.1.integrableOn hbot

namespace Model

variable {n dn : ℝ → ℝ} {b m a c : ℝ} (H : Model n dn b m a c)

theorem tail_majorant (q : ℝ) :
    |H.outer.kernel q| ≤ (6 * (m / b)) * (weight q / scale q) := by
  let r := H.outer.radius q
  have hr : b / 2 ≤ r := (H.outer.radius_gt q).le
  have j := H.jet _ hr
  have hp := H.outer.slope_pos (H.outer.radius_gt q).le
  have hd : 1 / 2 ≤ slope n dn r := (H.outer.slopeBounds _ (H.outer.radius_gt q).le).1
  have hu := div_nonneg (div_nonneg H.hm H.hb.le) (scale_pos q).le
  have he : m / r = m / b / scale q * n r := by
    have hR : r * n r = b * scale q := H.outer.radial_eq q
    have hpos : 0 < r := H.outer.radius_pos _
    field_simp [H.hb.ne', (scale_pos q).ne']
    linear_combination -m * hR
  have hz := (j.displaced hu he).2.1
  have hb' : |H.outer.gain q| ≤ 6 * (m / b / scale q) := by
    rw [Outer.gain, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact j.grad.trans (by
      change 2 * (m / r) ≤ 6 * (m / b / scale q) * slope n dn r
      nlinarith [mul_le_mul_of_nonneg_left hd hu])
  rw [Outer.kernel, abs_mul, abs_of_pos (weight_pos q)]
  exact (mul_le_mul_of_nonneg_left hb' (weight_pos q).le).trans_eq (by ring)

theorem phase_tail {q : ℝ} (hq : q ≤ 0) :
    |H.outer.phase q + H.outer.angle / 2| ≤ 6 * (m / b) * (1 / scale q ^ 2) := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := q) (fun t _ => H.outer.phase_deriv t)
    H.outer.kernel_integrable.integrableOn H.outer.phase_bot
  rw [sub_neg_eq_add] at h
  rw [← h, ← Real.norm_eq_abs]
  have hi := (first_moment.1.const_mul (6 * (m / b))).integrableOn (s := Iic q)
  have he := norm_integral_le_of_norm_le hi
    (f := H.outer.kernel) (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact H.tail_majorant t)
  rw [integral_const_mul, first_tail] at he
  exact he.trans (mul_le_mul_of_nonneg_left (scale_tail hq).2
    (mul_nonneg (by norm_num) (div_nonneg H.hm H.hb.le)))

/-- Error from cutting the arclength integral at arbitrary points on the
two sides of the turning point. -/
theorem truncated (P : Ray H.outer) {u v : ℝ} (hu : P.q u ≤ 0) (hv : 0 ≤ P.q v) :
    |(∫ s in u..v, P.rate s) - H.outer.angle| ≤
      6 * (m / b) * (weight (P.q u) + weight (P.q v)) := by
  have ha := H.phase_tail hu
  have hz := H.phase_tail (neg_nonpos.mpr hv)
  rw [H.outer.phase_neg, scale_neg] at hz
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => P.turn_deriv s)
      (P.rotation_integral.1.intervalIntegrable (a := u) (b := v)), Ray.turn, Ray.turn, weight_eq, weight_eq]
  obtain ⟨hl, hh⟩ := abs_le.mp ha
  obtain ⟨hl', hh'⟩ := abs_le.mp hz
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem small_turn : |H.outer.angle| < π / 2 := by
  have hi := first_moment.1.const_mul (6 * (m / b))
  have he := norm_integral_le_of_norm_le hi (f := H.outer.kernel)
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact H.tail_majorant t)
  rw [Real.norm_eq_abs, integral_const_mul, first_moment.2] at he
  have h : m / b ≤ 1 / 8 := (div_le_iff₀ H.hb).mpr (by linarith [H.weak])
  exact he.trans_lt (by linarith [Real.pi_gt_three])

/-- The measured principal angle of the incoming and outgoing vectors. -/
theorem principal_deflection (P : Ray H.outer) :
    ∃ U V X Y : ℝ, U ^ 2 + V ^ 2 = 1 ∧ X ^ 2 + Y ^ 2 = 1 ∧
      Tendsto P.vx atBot (𝓝 U) ∧ Tendsto P.vy atBot (𝓝 V) ∧
      Tendsto P.vx atTop (𝓝 X) ∧ Tendsto P.vy atTop (𝓝 Y) ∧
      arccos (U * X + V * Y) = |∫ s, P.rate s| := by
  obtain ⟨U, V, hu, hi₁, hi₂, ho₁, ho₂⟩ := P.asymptotic_velocity
  refine ⟨U, V, _, _, hu, ?_, hi₁, hi₂, ho₁, ho₂, ?_⟩
  · linear_combination (U ^ 2 + V ^ 2) * Real.sin_sq_add_cos_sq H.outer.angle + hu
  · have hcos : U * (U * cos H.outer.angle + V * sin H.outer.angle) +
        V * (V * cos H.outer.angle - U * sin H.outer.angle) = cos H.outer.angle := by
      linear_combination cos H.outer.angle * hu
    rw [P.rotation_integral.2, hcos, ← Real.cos_abs]
    exact Real.arccos_cos (abs_nonneg _) (by linarith [H.small_turn, Real.pi_pos])

end Model

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

theorem angle_nonneg (h : ∀ r, E.cut < r → dn r ≤ 0) : 0 ≤ E.angle := by
  apply integral_nonneg
  intro q
  exact mul_nonneg (weight_pos q).le (div_nonneg (neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (E.radius_pos q).le (h _ (E.radius_gt q))))
      (E.slope_pos (E.radius_gt q).le).le)

theorem angle_pos (h : ∀ r, E.cut < r → dn r < 0) : 0 < E.angle := by
  have hk (q : ℝ) : 0 < E.kernel q :=
    mul_pos (weight_pos q) (div_pos (neg_pos.mpr
      (mul_neg_of_pos_of_neg (E.radius_pos q) (h _ (E.radius_gt q))))
        (E.slope_pos (E.radius_gt q).le))
  exact integral_pos_of_integrable_nonneg_ne_zero E.kernel_cont E.kernel_integrable
    (fun q => (hk q).le) (hk 0).ne'

end Outer
end SeedCore.V5.B5Bend
end

/-!
# Scattering observables in the original SEED ray conventions

The angle used in the perturbation statements is identified with the
principal angle of the incoming and outgoing asymptotic lines. The raw
second derivative formula, with no bundled ray in its hypotheses, also
applies outside the small-parameter regime.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_UnifiedEYMHPlebanski

/-- Clockwise signed curvature of an arclength trajectory. -/
def curvature (x y : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv y s * deriv (deriv x) s - deriv x s * deriv (deriv y) s

theorem Ray.rate_curvature {n dn : ℝ → ℝ} {b : ℝ} {E : Outer n dn b} (P : Ray E) :
    P.rate = curvature P.x P.y := by
  have hx : deriv P.x = P.vx := funext fun s => (P.law s).2.2.1.deriv
  have hy : deriv P.y = P.vy := funext fun s => (P.law s).2.2.2.1.deriv
  funext s
  rw [curvature, hx, hy, Ray.rate]

/-- End-to-end formula directly from the component momentum law. The speed,
position relative to the exterior and angular momentum are initial data.
Every convergence and the nondegeneracy of the turn are conclusions. -/
theorem seed_scattering {n dn x y u v : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)
    (hRay : IsFermatSphericalRay n dn x y u v)
    (he : E.cut ≤ √(x 0 ^ 2 + y 0 ^ 2)) (hu : u 0 ^ 2 + v 0 ^ 2 = 1)
    (hL : opticalAngularMomentum n x y u v 0 = -b) :
    let r := fun s => √(x s ^ 2 + y s ^ 2)
    (∀ s, deriv x s ^ 2 + deriv y s ^ 2 = 1) ∧
    Tendsto r atBot atTop ∧ Tendsto r atTop atTop ∧
    (∃ t, r t = E.radius 0 ∧ opticalRadius n (r t) = b ∧
      (∀ s, s ≠ t → r t < r s) ∧ deriv r t = 0 ∧ 0 < deriv (deriv r) t) ∧
    Integrable (curvature x y) ∧ IntegrableOn (polarDensity n b) (Ioi (E.radius 0)) ∧
    (∫ s, curvature x y s) = 2 * (∫ R in Ioi (E.radius 0), polarDensity n b R) - π := by
  intro r
  let P : Ray E := ⟨x, y, u, v, hRay, he, hu, hL⟩
  refine ⟨?_, P.escapes.1, P.escapes.2, ?_, ?_⟩
  · intro s
    rw [(hRay s).2.2.1.deriv, (hRay s).2.2.2.1.deriv]
    exact P.unit s
  · obtain ⟨t, hq, hr, _, hmin, _, _⟩ := P.turning
    have h := P.turning_acceleration hq
    exact ⟨t, hr, (congrArg (opticalRadius n) hr).trans E.turn_eq, hmin, h.1, h.2.2⟩
  · have h := P.scattering_formula
    rw [P.rate_curvature] at h
    exact h

theorem Model.measured {n dn : ℝ → ℝ} {b m a c : ℝ} (H : Model n dn b m a c)
    (P : Ray H.outer) (hg : ∀ r, b / 2 < r → dn r ≤ 0) :
    ∃ X Y U V : ℝ, P.follows X Y atBot ∧ P.follows U V atTop ∧
      arccos (X * U + Y * V) = (∫ s, P.rate s) ∧
      arccos (X * U + Y * V) =
        2 * (∫ r in Ioi (H.outer.radius 0), polarDensity n b r) - π ∧
      arccos (X * U + Y * V) < π / 2 := by
  obtain ⟨X, Y, hi, ho⟩ := P.asymptotes H.normalized
  have hp := H.outer.angle_nonneg hg
  have hs : H.outer.angle < π / 2 := (le_abs_self _).trans_lt H.small_turn
  have he : arccos (X * (X * cos H.outer.angle + Y * sin H.outer.angle) +
      Y * (Y * cos H.outer.angle - X * sin H.outer.angle)) = H.outer.angle := by
    have hc : X * (X * cos H.outer.angle + Y * sin H.outer.angle) +
        Y * (Y * cos H.outer.angle - X * sin H.outer.angle) = cos H.outer.angle := by
      linear_combination cos H.outer.angle * hi.1
    rw [hc]
    exact Real.arccos_cos hp (by linarith [Real.pi_pos])
  exact ⟨X, Y, _, _, hi, ho, he.trans P.rotation_integral.2.symm,
    he.trans H.outer.polar_formula, he.trans_lt hs⟩

theorem ppn_observed {γ M b : ℝ} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hb : 0 < b)
    (hw : 8 * (paramScale γ * M) ≤ b) (P : Ray (ppn_model hγ hM hb hw).outer) :
    ∃ X Y U V : ℝ, P.follows X Y atBot ∧ P.follows U V atTop ∧
      let δ := arccos (X * U + Y * V)
      δ = (∫ s, curvature P.x P.y s) ∧ δ < π / 2 ∧
      |δ - (∫ x, deflectionIntegrand γ M b x)| ≤ 9 * π * (paramScale γ * (M / b)) ^ 2 ∧
      |δ - (2 * (1 + γ) * M / b + 2 * π * (1 + γ) * (M / b) ^ 2)| ≤
        64 * π * (paramScale γ * (M / b)) ^ 3 ∧
      |(δ - (∫ x, deflectionFullIntegrand γ M b x)) - π / 2 * (1 + γ) ^ 2 * (M / b) ^ 2| ≤
        74 * π * (paramScale γ * (M / b)) ^ 3 := by
  have hg (r : ℝ) (hr : b / 2 < r) : opticalIndexRadialDeriv γ M r ≤ 0 := by
    have hp := (ppn_regular hγ hM hb hw hr.le).2.2.2
    rw [opticalIndexRadialDeriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hM) (by positivity)
  obtain ⟨X, Y, U, V, hi, ho, he, _, hs⟩ := (ppn_model hγ hM hb hw).measured P hg
  refine ⟨X, Y, U, V, hi, ho, ?_⟩
  dsimp only
  rw [← P.rate_curvature, he]
  exact ⟨rfl, he.symm.trans_lt hs, ppn_born hγ hM hb hw P, ppn_exact hγ hM hb hw P,
    ppn_correction hγ hM hb hw P⟩

theorem schwarzschild_observed {M b : ℝ} (hM : 0 ≤ M) (hb : 0 < b)
    (hw : 16 * M ≤ b) (P : Ray (schw_model hM hb hw).outer) :
    ∃ X Y U V : ℝ, P.follows X Y atBot ∧ P.follows U V atTop ∧
      let δ := arccos (X * U + Y * V)
      δ = (∫ s, curvature P.x P.y s) ∧ δ < π / 2 ∧
      |δ - (∫ x, deflectionIntegrand 1 M b x)| ≤ 36 * π * (M / b) ^ 2 ∧
      |δ - (4 * M / b + 15 * π / 4 * (M / b) ^ 2)| ≤ 512 * π * (M / b) ^ 3 ∧
      |(δ - (∫ x, straightDensity (schwIndexRadialDeriv M) b x)) - 2 * π * (M / b) ^ 2| ≤
        592 * π * (M / b) ^ 3 := by
  have hg (r : ℝ) (hr : b / 2 < r) : schwIndexRadialDeriv M r ≤ 0 := by
    have hp := (half_pos hb).trans hr
    have hh : 0 ≤ 2 - M / (2 * r) := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
      (by linarith))
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)) hh)
      (sq_nonneg _)
  obtain ⟨X, Y, U, V, hi, ho, he, _, hs⟩ := (schw_model hM hb hw).measured P hg
  refine ⟨X, Y, U, V, hi, ho, ?_⟩
  dsimp only
  rw [← P.rate_curvature, he]
  exact ⟨rfl, he.symm.trans_lt hs, schw_born hM hb hw P, schw_exact hM hb hw P, schw_correction hM hb hw P⟩

end SeedCore.V5.B5Bend
end

/-!
# Uniform expansion on finite intervals of physical arclength

The symmetric window of the bent ray is centred at the unique turn. Its
half-length L is measured in arclength. The reference line has the same
half-length L in x. The estimates below account for the difference between
q(s) and (s-s₀)/b, uniformly in L.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_UnifiedEYMHPlebanski

theorem span_bound {f g : ℝ → ℝ} (hg : Integrable g) (h : ∀ t, |f t| ≤ g t) (u v : ℝ) :
    |∫ s in u..v, f s| ≤ ∫ s, g s := by
  rw [← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  exact (norm_integral_le_of_norm_le hg.integrableOn
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact h t)).trans
      (setIntegral_le_integral hg (Eventually.of_forall fun t => (abs_nonneg _).trans (h t)))

/-- Finite version of the second moment. -/
def secondFactor (q : ℝ) : ℝ := arctan q + q / (1 + q ^ 2)

theorem secondFactor_deriv (q : ℝ) : HasDerivAt secondFactor (2 * weight q ^ 2) q := by
  have hh := (hasDerivAt_pow 2 q).const_add (1 : ℝ)
  refine ((Real.hasDerivAt_arctan q).add ((hasDerivAt_id q).div hh
    (by positivity))).congr_deriv ?_
  simp only [id_eq, weight]
  norm_num
  field_simp
  ring

theorem secondFactor_limit : Tendsto secondFactor atTop (𝓝 (π / 2)) := by
  have h : Tendsto (fun q : ℝ => q / (1 + q ^ 2)) atTop (𝓝 0) := by
    have hh := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have hi := hh.div ((hh.pow 2).const_add 1) (by norm_num)
    simp only [zero_div] at hi
    refine hi.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    change q⁻¹ / (1 + q⁻¹ ^ 2) = q / (1 + q ^ 2)
    field_simp
    ring
  simpa only [add_zero] using!
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).add h

theorem signed_moments (T : ℝ) :
    (∫ q in (-T)..T, weight q / scale q) = 2 * (T / scale T) ∧
    (∫ q in (-T)..T, weight q ^ 2) = secondFactor T := by
  have hd (q : ℝ) : HasDerivAt (fun t => t / scale t) (weight q / scale q) q := by
    refine ((hasDerivAt_id q).div (scale_deriv q) (scale_pos q).ne').congr_deriv ?_
    rw [weight_eq, id_eq]
    field_simp [(scale_pos q).ne']
    linarith [scale_sq q]
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q)
      (first_moment.1.intervalIntegrable (a := -T) (b := T)), scale_neg]
    ring
  · have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun q _ => secondFactor_deriv q) ((weight_sq_int.const_mul 2).intervalIntegrable (a := -T) (b := T))
    rw [intervalIntegral.integral_const_mul, secondFactor, secondFactor,
      Real.arctan_neg, neg_sq, neg_div] at he
    unfold secondFactor
    linarith

def windowSeries (a c e T : ℝ) : ℝ := 2 * a * e * (T / scale T) + c * e ^ 2 * secondFactor T

theorem window_estimate {g : ℝ → ℝ} {a c e C : ℝ} (hg : Integrable g)
    (he : 0 ≤ e) (hC : 0 ≤ C)
    (h : ∀ q, |g q - profile a c e q| ≤ weight q * (C * (e / scale q) ^ 3)) (T : ℝ) :
    |(∫ q in (-T)..T, g q) - windowSeries a c e T| ≤ π / 2 * C * e ^ 3 := by
  have hp : (∫ q in (-T)..T, profile a c e q) = windowSeries a c e T := by
    unfold profile windowSeries
    rw [intervalIntegral.integral_add ((first_moment.1.const_mul (a * e)).intervalIntegrable (a := -T) (b := T))
      ((weight_sq_int.const_mul (c * e ^ 2)).intervalIntegrable (a := -T) (b := T)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      (signed_moments T).1, (signed_moments T).2]
    ring
  rw [← hp, ← intervalIntegral.integral_sub (hg.intervalIntegrable (a := -T) (b := T))
    (profile_int a c e).intervalIntegrable]
  have hi := weight_sq_int.const_mul (C * e ^ 3)
  have hl (q : ℝ) : |g q - profile a c e q| ≤ C * e ^ 3 * weight q ^ 2 := by
    apply (h q).trans
    rw [weight_eq]
    have hs := scale_pos q
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (one_le_scale q) (show 0 ≤ C * e ^ 3 by positivity)]
  have hb := span_bound hi hl (-T) T
  rw [integral_const_mul, second_moment] at hb
  exact hb.trans_eq (by ring)

namespace Model

variable {n dn : ℝ → ℝ} {b m a c : ℝ} (H : Model n dn b m a c)

theorem travel_control (q : ℝ) :
    |H.outer.travel q / b - q| ≤ 22 * π * (m / b) ^ 2 := by
  let f := fun t => 1 / slope n dn (H.outer.radius t) - 1
  have hf : Continuous f := (continuous_const.div H.outer.slope_cont
    (fun t => (H.outer.slope_pos (H.outer.radius_gt t).le).ne')).sub continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s => H.outer.travel s / b - s) (f t) t := by
    refine (((H.outer.travel_deriv t).div_const b).sub (hasDerivAt_id t)).congr_deriv ?_
    unfold f
    field_simp [H.hb.ne', (H.outer.slope_pos (H.outer.radius_gt t).le).ne']
  have he : H.outer.travel q / b - q = ∫ s in (0 : ℝ)..q, f s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hf.intervalIntegrable _ _)]
    simp [Outer.travel]
  have hl (t : ℝ) : |f t| ≤ 22 * (m / b) ^ 2 * weight t := by
    let r := H.outer.radius t
    have hr : b / 2 ≤ r := (H.outer.radius_gt t).le
    have hR : r * n r = b * scale t := H.outer.radial_eq t
    have hm : m / r = m / b / scale t * n r := by
      have hp : 0 < r := H.outer.radius_pos _
      field_simp [H.hb.ne', (scale_pos t).ne']
      linear_combination -m * hR
    have j := H.jet _ hr
    have hu := div_nonneg (div_nonneg H.hm H.hb.le) (scale_pos t).le
    have hz := pow_le_pow_left₀ j.hz (j.displaced hu hm).2.1 2
    have hD : 0 < slope n dn r := H.outer.slope_pos hr
    have hD' : 1 / 2 ≤ slope n dn r := (H.outer.slopeBounds _ hr).1
    have hv : |slope n dn r - 1| ≤ 6 * (m / r) ^ 2 := by
      simpa only [slope, sub_neg_eq_add] using j.flat
    change |1 / slope n dn r - 1| ≤ _
    rw [show 1 / slope n dn r - 1 = -(slope n dn r - 1) / slope n dn r by
        field_simp; ring, abs_div, abs_neg, abs_of_pos hD, div_le_iff₀ hD]
    have hi : 22 * (m / b) ^ 2 * weight t = 22 * (m / b / scale t) ^ 2 := by
      rw [weight_eq]; ring
    rw [hi]
    exact hv.trans (by nlinarith [mul_le_mul_of_nonneg_left hD' (sq_nonneg (m / b / scale t))])
  have hb := span_bound (weight_int.const_mul (22 * (m / b) ^ 2)) hl 0 q
  rw [integral_const_mul, weight_integral] at hb
  rw [he]
  exact hb.trans_eq (by ring)

theorem phase_lipschitz (q t : ℝ) :
    |H.outer.phase q - H.outer.phase t| ≤ 6 * (m / b) * |q - t| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => H.outer.phase_deriv s)
      (H.outer.kernel_integrable.intervalIntegrable (a := t) (b := q)), ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s _
  rw [Real.norm_eq_abs]
  have he := div_nonneg H.hm H.hb.le
  exact (H.tail_majorant s).trans (mul_le_of_le_one_right (by positivity)
    ((div_le_one (scale_pos s)).mpr ((inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s] :
      1 ≤ 1 + s ^ 2)).trans (one_le_scale s))))

theorem endpoint_bound (P : Ray H.outer) {t : ℝ} (ht : P.q t = 0) (L : ℝ) :
    |H.outer.phase (P.q (t + L)) - H.outer.phase (L / b)| ≤ 132 * π * (m / b) ^ 3 := by
  have he : H.outer.travel (P.q (t + L)) = L := by
    have ha := P.travel_offset (t + L)
    have hz := P.travel_offset t
    rw [ht, show H.outer.travel 0 = 0 by simp [Outer.travel]] at hz
    linarith
  have hl := H.travel_control (P.q (t + L))
  rw [he, abs_sub_comm] at hl
  have hp := div_nonneg H.hm H.hb.le
  exact (H.phase_lipschitz _ _).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring))

theorem bent_window (P : Ray H.outer) {t : ℝ} (ht : P.q t = 0) (L : ℝ) :
    |(∫ s in (t - L)..(t + L), P.rate s) - windowSeries a (a ^ 2 + c) (m / b) (L / b)| ≤
      328 * π * (m / b) ^ 3 := by
  have ha := abs_le.mp (H.endpoint_bound P ht L)
  have hz := H.endpoint_bound P ht (-L)
  rw [← sub_eq_add_neg, neg_div] at hz
  have hb := window_estimate H.outer.kernel_integrable (div_nonneg H.hm H.hb.le)
    (by norm_num) H.exact_local (L / b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => H.outer.phase_deriv s)
    (H.outer.kernel_integrable.intervalIntegrable (a := -(L / b)) (b := L / b))] at hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => P.turn_deriv s)
    (P.rotation_integral.1.intervalIntegrable (a := t - L) (b := t + L)), Ray.turn, Ray.turn]
  obtain ⟨hl, hh⟩ := abs_le.mp hz
  obtain ⟨hl', hh'⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩

include H in
theorem straight_window (L : ℝ) :
    |(∫ x in (-L)..L, straightDensity dn b x) - windowSeries a c (m / b) (L / b)| ≤
      10 * π * (m / b) ^ 3 := by
  have hi (q : ℝ) :
      |lineKernel dn b q - profile a c (m / b) q| ≤ weight q * (20 * (m / b / scale q) ^ 3) := by
    have h := (H.jet _ ((half_le_self H.hb.le).trans
      (le_mul_of_one_le_right H.hb.le (one_le_scale q)))).grad_quad
    rw [← div_div] at h
    rw [lineKernel, profile_eq, ← mul_sub, abs_mul, abs_of_pos (weight_pos q)]
    exact mul_le_mul_of_nonneg_left h (weight_pos q).le
  have he : (∫ q in (-(L / b))..(L / b), lineKernel dn b q) =
      ∫ x in (-L)..L, straightDensity dn b x := by
    simp_rw [← H.line_eq]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left _ H.hb.ne', smul_eq_mul,
      mul_inv_cancel_left₀ H.hb.ne', mul_neg, mul_div_cancel₀ _ H.hb.ne']
  rw [← he]
  exact (window_estimate H.line_integrable (div_nonneg H.hm H.hb.le)
    (by norm_num) hi (L / b)).trans_eq (by ring)

theorem path_window (P : Ray H.outer) {t : ℝ} (ht : P.q t = 0) (L : ℝ) :
    |((∫ s in (t - L)..(t + L), P.rate s) - (∫ x in (-L)..L, straightDensity dn b x)) -
      a ^ 2 * (m / b) ^ 2 * secondFactor (L / b)| ≤ 338 * π * (m / b) ^ 3 := by
  obtain ⟨ha, ha'⟩ := abs_le.mp (H.bent_window P ht L)
  obtain ⟨hb, hb'⟩ := abs_le.mp (H.straight_window L)
  unfold windowSeries at ha ha' hb hb'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Model

section PPN

variable {γ M b : ℝ} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hb : 0 < b)
  (hw : 8 * (paramScale γ * M) ≤ b)

theorem finite_born (γ M L : ℝ) {b : ℝ} (hb : 0 < b) :
    deflectionIntegral γ M b L = 2 * (1 + γ) * (M / b) * (L / b / scale (L / b)) := by
  have hs : √(L ^ 2 + b ^ 2) = b * scale (L / b) := by
    rw [show L ^ 2 + b ^ 2 = b ^ 2 * (1 + (L / b) ^ 2) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb.le]
    rfl
  rw [deflectionIntegral_exact γ M hb, hs]
  ring

include hγ hM hb hw in
theorem ppn_straight_window (L : ℝ) :
    |deflectionFullIntegral γ M b L - (deflectionIntegral γ M b L +
      (1 + γ) * (3 - γ) * (M / b) ^ 2 * secondFactor (L / b))| ≤
      10 * π * (paramScale γ * (M / b)) ^ 3 := by
  have he : deflectionIntegral γ M b L + (1 + γ) * (3 - γ) * (M / b) ^ 2 * secondFactor (L / b) =
      windowSeries (ppnA γ) (ppnC γ) (paramScale γ * M / b) (L / b) := by
    rw [finite_born γ M L hb]
    unfold windowSeries ppnC ppnH ppnA
    field_simp [(param_pos γ).ne', (scale_pos (L / b)).ne']
    ring
  rw [deflectionFullIntegral, ← full_density_eq, he]
  exact ((ppn_model hγ hM hb hw).straight_window L).trans_eq (by ring)

theorem ppn_window (P : Ray (ppn_model hγ hM hb hw).outer) {t : ℝ}
    (ht : P.q t = 0) (L : ℝ) :
    |(∫ s in (t - L)..(t + L), P.rate s) -
      (deflectionIntegral γ M b L + 4 * (1 + γ) * (M / b) ^ 2 * secondFactor (L / b))| ≤
      328 * π * (paramScale γ * (M / b)) ^ 3 := by
  have he : deflectionIntegral γ M b L + 4 * (1 + γ) * (M / b) ^ 2 * secondFactor (L / b) =
      windowSeries (ppnA γ) (ppnA γ ^ 2 + ppnC γ) (paramScale γ * M / b) (L / b) := by
    rw [finite_born γ M L hb]
    unfold windowSeries ppnC ppnH ppnA
    field_simp [(param_pos γ).ne', (scale_pos (L / b)).ne']
    ring
  rw [he]
  exact ((ppn_model hγ hM hb hw).bent_window P ht L).trans_eq (by ring)

theorem ppn_path_window (P : Ray (ppn_model hγ hM hb hw).outer) {t : ℝ}
    (ht : P.q t = 0) (L : ℝ) :
    |((∫ s in (t - L)..(t + L), P.rate s) - deflectionFullIntegral γ M b L) -
      (1 + γ) ^ 2 * (M / b) ^ 2 * secondFactor (L / b)| ≤
      338 * π * (paramScale γ * (M / b)) ^ 3 := by
  have he : (1 + γ) ^ 2 * (M / b) ^ 2 = ppnA γ ^ 2 * (paramScale γ * M / b) ^ 2 := by
    unfold ppnA
    field_simp [(param_pos γ).ne']
  rw [deflectionFullIntegral, ← full_density_eq, he]
  exact ((ppn_model hγ hM hb hw).path_window P ht L).trans_eq (by ring)

theorem schw_window (hw : 16 * M ≤ b) (P : Ray (schw_model hM hb hw).outer)
    {t : ℝ} (ht : P.q t = 0) (L : ℝ) :
    |(∫ s in (t - L)..(t + L), P.rate s) -
      (deflectionIntegral 1 M b L + 15 / 2 * (M / b) ^ 2 * secondFactor (L / b))| ≤
      2624 * π * (M / b) ^ 3 := by
  have he : deflectionIntegral 1 M b L + 15 / 2 * (M / b) ^ 2 * secondFactor (L / b) =
      windowSeries 1 (1 ^ 2 + 7 / 8) (2 * M / b) (L / b) := by
    rw [finite_born 1 M L hb]
    unfold windowSeries
    ring
  rw [he]
  exact ((schw_model hM hb hw).bent_window P ht L).trans_eq (by ring)

theorem schw_path_window (hw : 16 * M ≤ b) (P : Ray (schw_model hM hb hw).outer)
    {t : ℝ} (ht : P.q t = 0) (L : ℝ) :
    |((∫ s in (t - L)..(t + L), P.rate s) -
      (∫ x in (-L)..L, straightDensity (schwIndexRadialDeriv M) b x)) -
      4 * (M / b) ^ 2 * secondFactor (L / b)| ≤ 2704 * π * (M / b) ^ 3 := by
  rw [show 4 * (M / b) ^ 2 = (1 : ℝ) ^ 2 * (2 * M / b) ^ 2 by ring]
  exact ((schw_model hM hb hw).path_window P ht L).trans_eq (by ring)

end PPN

end SeedCore.V5.B5Bend
end
