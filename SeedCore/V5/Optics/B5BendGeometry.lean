import SeedCore.V5.Optics.B5BendExistence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

/-!
# General exterior initial data

Translation in arclength and rotation of the plane transport the canonical
solution to every admissible datum. Reflection gives the formula for the
opposite angular momentum. No local Lipschitz bound on dn is needed on
this branch.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

namespace Ray

variable {n dn : ℝ → ℝ} {b : ℝ} {E : Outer n dn b} (P : Ray E)

private theorem component_shift {f g : ℝ → ℝ} {t s df dg : ℝ}
    (a c : ℝ) (hf : HasDerivAt f df (s + t)) (hg : HasDerivAt g dg (s + t)) :
    HasDerivAt (fun z => a * f (z + t) + c * g (z + t)) (a * df + c * dg) s := by
  refine (((hf.const_mul a).add (hg.const_mul c)).comp s
    ((hasDerivAt_id s).add_const t)).congr_deriv ?_
  rw [mul_one]

private theorem rotated_norm (x y : ℝ) {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) :
    (a * x + -c * y) ^ 2 + (c * x + a * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * h

def move (t : ℝ) {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) : Ray E where
  x := fun s => a * P.x (s + t) + -c * P.y (s + t)
  y := fun s => c * P.x (s + t) + a * P.y (s + t)
  vx := fun s => a * P.vx (s + t) + -c * P.vy (s + t)
  vy := fun s => c * P.vx (s + t) + a * P.vy (s + t)
  law := by
    intro s
    obtain ⟨hr, hn, hx, hy, hpx, hpy⟩ := P.law (s + t)
    dsimp only
    simp_rw [rotated_norm _ _ h]
    refine ⟨hr, hn, component_shift a (-c) hx hy, component_shift c a hx hy, ?_, ?_⟩
    · have he (z : ℝ) : n (√(P.x (z + t) ^ 2 + P.y (z + t) ^ 2)) *
          (a * P.vx (z + t) + -c * P.vy (z + t)) =
        a * (n (P.r (z + t)) * P.vx (z + t)) + -c * (n (P.r (z + t)) * P.vy (z + t)) := by
        unfold r
        ring
      simp_rw [he]
      refine (component_shift a (-c) hpx hpy).congr_deriv ?_
      ring
    · have he (z : ℝ) : n (√(P.x (z + t) ^ 2 + P.y (z + t) ^ 2)) *
          (c * P.vx (z + t) + a * P.vy (z + t)) =
        c * (n (P.r (z + t)) * P.vx (z + t)) + a * (n (P.r (z + t)) * P.vy (z + t)) := by
        unfold r
        ring
      simp_rw [he]
      refine (component_shift c a hpx hpy).congr_deriv ?_
      ring
  exterior0 := by
    rw [rotated_norm _ _ h]
    exact (P.outside _).le
  speed0 := by rw [rotated_norm _ _ h, P.unit]
  impact := by
    rw [opticalAngularMomentum, rotated_norm _ _ h, zero_add]
    change n (P.r t) * _ = -b
    linear_combination n (P.r t) * (P.x t * P.vy t - P.y t * P.vx t) * h + P.cross t

theorem move_q (t : ℝ) {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) : (P.move t h).q 0 = P.q t := by
  unfold q r proj
  simp only [move, zero_add, rotated_norm _ _ h]
  congr 2
  linear_combination (P.x t * P.vx t + P.y t * P.vy t) * h

include P in
theorem prescribed (q u v : ℝ) (hu : u ^ 2 + v ^ 2 = 1) :
    ∃ Q : Ray E, Q.q 0 = q ∧ Q.vx 0 = u ∧ Q.vy 0 = v := by
  obtain ⟨t, ht⟩ := P.q_ranges.2.2.2 q
  let a := u * P.vx t + v * P.vy t
  let c := v * P.vx t - u * P.vy t
  have h : a ^ 2 + c ^ 2 = 1 := by
    unfold a c
    linear_combination (u ^ 2 + v ^ 2) * P.unit t + hu
  refine ⟨P.move t h, (P.move_q t h).trans ht, ?_, ?_⟩
  · simp only [move, zero_add, a, c]
    linear_combination u * P.unit t
  · simp only [move, zero_add, a, c]
    linear_combination v * P.unit t

end Ray

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

/-- Global solution of the initial-value problem on the regular exterior.
Only data at zero enter the hypotheses. -/
theorem exterior_ivp {x y u v : ℝ} (hr : E.cut ≤ √(x ^ 2 + y ^ 2))
    (hu : u ^ 2 + v ^ 2 = 1) (hm : n (√(x ^ 2 + y ^ 2)) * (x * v - y * u) = -b) :
    ∃! P : Ray E, P.x 0 = x ∧ P.y 0 = y ∧ P.vx 0 = u ∧ P.vy 0 = v := by
  let r := √(x ^ 2 + y ^ 2)
  let q := n r * (x * u + y * v) / b
  change n r * (x * v - y * u) = -b at hm
  have hp := E.hcut.trans_le hr
  have hn := E.n_pos hr
  have hq : b * q = n r * (x * u + y * v) := mul_div_cancel₀ _ E.hb.ne'
  have hr₂ : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hc : (n r * (x * v - y * u)) ^ 2 = b ^ 2 := by rw [hm, neg_sq]
  have ho : opticalRadius n r = b * scale q := by
    have h₁ : 0 < opticalRadius n r := mul_pos hp hn
    have h₂ := mul_pos E.hb (scale_pos q)
    have h : opticalRadius n r ^ 2 = (b * scale q) ^ 2 := by
      rw [mul_pow b, scale_sq, mul_add, mul_one, ← mul_pow, hq, ← hc, opticalRadius,
        mul_pow r, hr₂]
      linear_combination -(x ^ 2 + y ^ 2) * n r ^ 2 * hu
    nlinarith
  obtain ⟨P, hP, hU, hV⟩ := E.canonical.prescribed q u v hu
  have hR : P.r 0 = r := by
    rw [← P.radius_q, hP, radius, ← ho, E.inv_left hr]
  have hx : P.x 0 = x := by
    rw [(P.position_formula _).1, hP, hU, hV, hR, div_eq_iff hn.ne']
    linear_combination u * hq - v * hm + x * n r * hu
  have hy : P.y 0 = y := by
    rw [(P.position_formula _).2, hP, hU, hV, hR, div_eq_iff hn.ne']
    linear_combination v * hq + u * hm + y * n r * hu
  refine ⟨P, ⟨hx, hy, hU, hV⟩, ?_⟩
  rintro Q ⟨hx', hy', hU', hV'⟩
  exact Q.eq_of_data (hx'.trans hx.symm) (hy'.trans hy.symm)
    (hU'.trans hU.symm) (hV'.trans hV.symm)

/-- Either sign of angular momentum. The orientation convention is a positive
clockwise deflection for an attractive index at incident height +b. -/
theorem signed_scattering {x y u v : ℝ → ℝ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hl : IsFermatSphericalRay n dn x y u v)
    (hr : E.cut ≤ √(x 0 ^ 2 + y 0 ^ 2)) (hu : u 0 ^ 2 + v 0 ^ 2 = 1)
    (hm : opticalAngularMomentum n x y u v 0 = -(σ * b)) :
    Integrable (fun s => v s * _root_.deriv u s - u s * _root_.deriv v s) ∧
    (∫ s, v s * _root_.deriv u s - u s * _root_.deriv v s) =
      σ * (2 * (∫ r in Ioi (E.radius 0), polarDensity n b r) - π) := by
  have hn (z : ℝ) : (σ * z) ^ 2 = z ^ 2 := by rw [mul_pow, hσ, one_mul]
  have he : IsFermatSphericalRay n dn x (fun t => σ * y t) u (fun t => σ * v t) := by
    intro s
    obtain ⟨hp, hne, hx, hy, hpx, hpy⟩ := hl s
    dsimp only
    simp_rw [hn]
    refine ⟨hp, hne, hx, hy.const_mul σ, hpx, ?_⟩
    simp_rw [mul_left_comm _ σ]
    exact hpy.const_mul σ
  have him : opticalAngularMomentum n x (fun t => σ * y t) u (fun t => σ * v t) 0 = -b := by
    rw [opticalAngularMomentum, hn]
    rw [opticalAngularMomentum] at hm
    linear_combination σ * hm - b * hσ
  let P : Ray E := ⟨x, fun t => σ * y t, u, fun t => σ * v t, he,
    by rw [hn]; exact hr, by rw [hn]; exact hu, him⟩
  have hrate : (fun s => v s * _root_.deriv u s - u s * _root_.deriv v s) = fun s => σ * P.rate s := by
    funext s
    change v s * _root_.deriv u s - u s * _root_.deriv v s =
      σ * (σ * v s * _root_.deriv u s - u s * _root_.deriv (fun t => σ * v t) s)
    rw [deriv_const_mul_field σ]
    linear_combination -(v s * _root_.deriv u s - u s * _root_.deriv v s) * hσ
  rw [hrate, integral_const_mul, P.scattering_formula.2.2]
  exact ⟨P.rotation_integral.1.const_mul σ, rfl⟩

end Outer
end SeedCore.V5.B5Bend
end

/-!
# Geometry of the turn

The spatial polar sweep and the rotation of the tangent differ by π on
a complete ray. At the single turning point the arclength acceleration is
positive, and the radial quadrature has an inverse square-root singularity
with an explicit finite nonzero leading coefficient.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

theorem root_slope :
    Tendsto (fun r => (opticalRadius n r ^ 2 - b ^ 2) / (r - E.radius 0))
      (𝓝[>] E.radius 0) (𝓝 (2 * b * slope n dn (E.radius 0))) := by
  have hd := (E.opt_deriv (E.radius_gt 0).le).pow 2
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  rw [slope_fun_def_field] at h
  norm_num [E.turn_eq] at h
  exact h

theorem singular_coefficient :
    0 < b / (E.radius 0 * √(2 * b * slope n dn (E.radius 0))) ∧
    Tendsto (fun r => √(r - E.radius 0) * polarDensity n b r)
      (𝓝[>] E.radius 0) (𝓝 (b / (E.radius 0 * √(2 * b * slope n dn (E.radius 0))))) := by
  have hp := E.radius_pos 0
  have hb := E.hb
  have hd := E.slope_pos (E.radius_gt 0).le
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] E.radius 0) (𝓝 (E.radius 0)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨by positivity, ?_⟩
  have h := (tendsto_const_nhds (x := b)).div (ht.mul E.root_slope.sqrt) (by positivity)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : E.radius 0 < r := hr
  have h₁ := E.radicand_pos hr'
  have h₂ := sub_pos.mpr hr'
  have hr₀ := hp.trans hr'
  change b / (r * √((opticalRadius n r ^ 2 - b ^ 2) / (r - E.radius 0))) = _
  rw [polarDensity, Real.sqrt_div h₁.le]
  field_simp

theorem sweep_change (q : ℝ) :
    slope n dn (E.radius q) / b * (E.kernel q + weight q) =
      b / (n (E.radius q) * E.radius q ^ 2) := by
  have hw : scale q = E.radius q * n (E.radius q) / b := by
    rw [eq_div_iff E.hb.ne', mul_comm]
    exact (E.radial_eq q).symm
  have hr := (E.radius_gt q).le
  rw [kernel, ← mul_add_one, gain_add_one, weight_eq, hw]
  field_simp [E.hb.ne', (E.slope_pos hr).ne', (E.n_pos hr).ne', (E.radius_pos q).ne']

end Outer

namespace Ray

variable {n dn : ℝ → ℝ} {b : ℝ} {E : Outer n dn b} (P : Ray E)

theorem radial_derivative (s : ℝ) :
    deriv P.r s = P.q s / scale (P.q s) := by
  rw [(P.radial_speed s).deriv]
  change b * P.q s / opticalRadius n (P.r s) = _
  rw [P.opt_eq, mul_div_mul_left _ _ E.hb.ne']

theorem radial_acceleration (s : ℝ) :
    HasDerivAt (deriv P.r) (slope n dn (P.r s) / (b * scale (P.q s) ^ 3)) s := by
  have hd (q : ℝ) : HasDerivAt (fun t => t / scale t) (1 / scale q ^ 3) q := by
    refine ((hasDerivAt_id q).div (scale_deriv q) (scale_pos q).ne').congr_deriv ?_
    rw [id_eq]
    field_simp [(scale_pos q).ne']
    linarith [scale_sq q]
  rw [funext P.radial_derivative]
  refine ((hd _).comp s (P.q_deriv s)).congr_deriv ?_
  ring

theorem turning_acceleration {s : ℝ} (hs : P.q s = 0) :
    deriv P.r s = 0 ∧ deriv (deriv P.r) s = slope n dn (E.radius 0) / b ∧
    0 < deriv (deriv P.r) s := by
  rw [P.radial_derivative, (P.radial_acceleration s).deriv, ← P.radius_q, hs,
    scale_zero, one_pow, mul_one, zero_div]
  exact ⟨rfl, rfl, div_pos (E.slope_pos (E.radius_gt 0).le) E.hb⟩

/-- Polar angle from the left normal to the incoming velocity, increasing
clockwise. This real-valued lift remains valid on winding trajectories. -/
def azimuth (s : ℝ) : ℝ := P.turn s + arctan (P.q s)

def sweepRate (s : ℝ) : ℝ := (P.y s * P.vx s - P.x s * P.vy s) / P.r s ^ 2

theorem sweep_eq (s : ℝ) : P.sweepRate s = b / (n (P.r s) * P.r s ^ 2) := by
  rw [sweepRate]
  field_simp [(P.r_pos s).ne', (E.n_pos (P.outside s).le).ne']
  linear_combination -P.cross s

theorem sweep_pos (s : ℝ) : 0 < P.sweepRate s := by
  rw [P.sweep_eq]
  exact div_pos E.hb (mul_pos (E.n_pos (P.outside s).le) (sq_pos_of_pos (P.r_pos s)))

theorem sweep_pullback (s : ℝ) : P.sweepRate s =
    slope n dn (P.r s) / b * (E.kernel (P.q s) + weight (P.q s)) := by
  rw [P.sweep_eq, ← P.radius_q s, E.sweep_change]

theorem azimuth_deriv (s : ℝ) : HasDerivAt P.azimuth (P.sweepRate s) s := by
  refine ((P.turn_deriv s).add (P.q_deriv s).arctan).congr_deriv ?_
  rw [P.sweep_pullback, P.rate_pullback, weight, one_div]
  ring

theorem azimuth_limits :
    Tendsto P.azimuth atBot (𝓝 (-(π / 2))) ∧
    Tendsto P.azimuth atTop (𝓝 (E.angle + π / 2)) := by
  have hm := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp P.q_ranges.2.1
  have hp := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp P.q_ranges.2.2.1
  exact ⟨by simpa only [zero_add] using! P.turn_limits.1.add hm, P.turn_limits.2.add hp⟩

theorem position_direction :
    ∃ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 ∧
      (∀ s, P.x s / P.r s = X * sin (P.azimuth s) - Y * cos (P.azimuth s)) ∧
      (∀ s, P.y s / P.r s = Y * sin (P.azimuth s) + X * cos (P.azimuth s)) := by
  obtain ⟨X, Y, hu, hx, hy⟩ := P.direction
  have he (s z : ℝ) : b * z / n (P.r s) / P.r s = z / scale (P.q s) := by
    rw [div_div, mul_comm (n (P.r s)), show P.r s * n (P.r s) = b * scale (P.q s)
      from P.opt_eq s, mul_div_mul_left _ _ E.hb.ne']
  refine ⟨X, Y, hu, ?_, ?_⟩
  · intro s
    rw [(P.position_formula s).1, he, hx, hy, azimuth, Real.sin_add, Real.cos_add,
      Real.sin_arctan, Real.cos_arctan, scale]
    ring
  · intro s
    rw [(P.position_formula s).2, he, hx, hy, azimuth, Real.sin_add, Real.cos_add,
      Real.sin_arctan, Real.cos_arctan, scale]
    ring

/-- Away from the minimum the polar speed equals the singular density times
the absolute radial speed. At the minimum use the regular sweep formula. -/
theorem radial_sweep {s : ℝ} (hq : P.q s ≠ 0) :
    |deriv P.r s| * polarDensity n b (P.r s) = P.sweepRate s := by
  have he : opticalRadius n (P.r s) ^ 2 - b ^ 2 = (b * P.q s) ^ 2 := by
    rw [P.opt_eq, mul_pow, scale_sq]
    ring
  have hn := E.n_pos (P.outside s).le
  have hr := P.r_pos s
  have h := mul_ne_zero E.hb.ne' hq
  rw [(P.radial_speed s).deriv, polarDensity, he, Real.sqrt_sq_eq_abs, abs_div,
    abs_of_pos (mul_pos hr hn), P.sweep_eq]
  field_simp [(abs_ne_zero.mpr h)]

theorem sweep_integral :
    Integrable P.sweepRate ∧ (∫ s, P.sweepRate s) = E.angle + π ∧
    (∫ s, P.sweepRate s) = 2 * ∫ r in Ioi (E.radius 0), polarDensity n b r := by
  have h := pullback (g := fun q => E.kernel q + weight q) P.q_deriv P.q_ranges.1.monotone
    P.q_ranges.2.2.2 (E.kernel_integrable.add weight_int)
  have he : (∫ s, P.sweepRate s) = E.angle + π := by
    rw [funext P.sweep_pullback, h.2, integral_add E.kernel_integrable weight_int, weight_integral]
    rfl
  refine ⟨by rw [funext P.sweep_pullback]; exact h.1, he, ?_⟩
  rw [he, E.polar_half]
  ring

end Ray
end SeedCore.V5.B5Bend
end

/-!
# True straight asymptotes from index normalization alone

An integration by parts in differential form removes the extra growth
of the factor q. Thus on a regular exterior branch, n → 1 suffices for
a transverse spatial asymptote at each end, even if the derivative of
the index changes sign or no explicit decay rate is given.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology

/-- If g' = -t f', both primitives have limits at the negative end and
g tends to zero, then the remaining change in f is of order o(1/|t|).
The comparison is local to the tail and does not use absolute convergence
of the derivative of g. -/
theorem derivative_tail {f g df : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (-t * df t) t)
    (hf₀ : Tendsto f atBot (𝓝 a)) (hg₀ : Tendsto g atBot (𝓝 0)) :
    Tendsto (fun t => t * (f t - a)) atBot (𝓝 0) := by
  let F := fun c t : ℝ => f t + (g t + c) / t
  have hd (c t : ℝ) (ht : t < 0) : HasDerivAt (F c) (-(g t + c) / t ^ 2) t := by
    refine ((hf t).add (((hg t).add_const c).div (hasDerivAt_id t) ht.ne)).congr_deriv ?_
    rw [id_eq]
    field_simp [ht.ne]
    ring
  have hlim (c : ℝ) : Tendsto (F c) atBot (𝓝 a) := by
    have h : Tendsto (fun t => (g t + c) / t) atBot (𝓝 0) :=
      (hg₀.add_const c).div_atBot tendsto_id
    simpa only [add_zero] using! hf₀.add h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨T, hT⟩ := eventually_atBot.1 (Metric.tendsto_nhds.mp hg₀ δ hδ)
  filter_upwards [eventually_le_atBot T, eventually_lt_atBot 0] with q hq hq'
  have hb (t : ℝ) (ht : t ≤ q) : -δ < g t ∧ g t < δ := by
    have h := hT t (ht.trans hq)
    rwa [Real.dist_eq, sub_zero, abs_lt] at h
  have hdc (c : ℝ) : ContinuousOn (F c) (Iic q) :=
    fun t ht => (hd c t (lt_of_le_of_lt ht hq')).continuousAt.continuousWithinAt
  have hdd (c : ℝ) : DifferentiableOn ℝ (F c) (interior (Iic q)) :=
    fun t ht => (hd c t (lt_of_le_of_lt (interior_subset ht) hq')).differentiableAt.differentiableWithinAt
  have hlo : F δ q ≤ a := by
    have hm : AntitoneOn (F δ) (Iic q) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) (hdc _) (hdd _)
      intro t ht
      have ht' : t ≤ q := interior_subset ht
      rw [(hd _ _ (ht'.trans_lt hq')).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(hb t ht').1]) (sq_nonneg _)
    apply ge_of_tendsto (hlim δ)
    filter_upwards [eventually_le_atBot q] with t ht using hm ht self_mem_Iic ht
  have hhi : a ≤ F (-δ) q := by
    have hm : MonotoneOn (F (-δ)) (Iic q) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _) (hdc _) (hdd _)
      intro t ht
      have ht' : t ≤ q := interior_subset ht
      rw [(hd _ _ (ht'.trans_lt hq')).deriv]
      exact div_nonneg (by linarith [(hb t ht').2]) (sq_nonneg _)
    apply le_of_tendsto (hlim (-δ))
    filter_upwards [eventually_le_atBot q] with t ht using hm ht self_mem_Iic ht
  unfold F at hlo hhi
  have h₁ := (div_le_iff_of_neg hq').mp (show (g q + δ) / q ≤ a - f q by linarith)
  have h₂ := (le_div_iff_of_neg hq').mp (show a - f q ≤ (g q + -δ) / q by linarith)
  obtain ⟨hl, hh⟩ := hb q le_rfl
  rw [Real.dist_eq, sub_zero, abs_lt]
  have hδ' : 3 * δ = ε := by unfold δ; ring
  constructor <;> linarith

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

theorem log_deriv (q : ℝ) :
    HasDerivAt (fun t => log (n (E.radius t))) (-q * E.kernel q) q := by
  have h := (E.radius_gt q).le
  have hn := E.n_pos h
  have hd := E.slope_pos h
  have hs := scale_pos q
  refine (((E.deriv _ h).comp q (E.radius_deriv q)).log hn.ne').congr_deriv ?_
  rw [Function.comp_apply, kernel, weight_eq, gain]
  field_simp
  have he : E.radius q * n (E.radius q) = b * scale q := E.radial_eq q
  linear_combination -q * dn (E.radius q) * he

theorem phase_product_bot (hn : Tendsto n atTop (𝓝 1)) :
    Tendsto (fun q => q * (E.phase q + E.angle / 2)) atBot (𝓝 0) := by
  have h : Tendsto (fun t => log (n (E.radius t))) atBot (𝓝 0) := by
    simpa only [Real.log_one] using! (hn.comp E.radius_bot).log one_ne_zero
  simpa only [sub_neg_eq_add] using derivative_tail E.phase_deriv E.log_deriv E.phase_bot h

theorem phase_product_top (hn : Tendsto n atTop (𝓝 1)) :
    Tendsto (fun q => q * (E.phase q - E.angle / 2)) atTop (𝓝 0) := by
  refine ((E.phase_product_bot hn).comp tendsto_neg_atTop_atBot).congr fun q => ?_
  simp only [Function.comp_def, E.phase_neg]
  ring

end Outer

namespace Ray

variable {n dn : ℝ → ℝ} {b : ℝ} {E : Outer n dn b} (P : Ray E)

/-- The unit tangent and the actual transverse position approach those
of the oriented line X y - Y x = b. -/
def follows (X Y : ℝ) (l : Filter ℝ) : Prop :=
  X ^ 2 + Y ^ 2 = 1 ∧ Tendsto P.vx l (𝓝 X) ∧ Tendsto P.vy l (𝓝 Y) ∧
  Tendsto (fun s => X * P.x s + Y * P.y s) l l ∧
  Tendsto (fun s => X * P.y s - Y * P.x s) l (𝓝 b)

private theorem follows_of_phase (hn : Tendsto n atTop (𝓝 1))
    {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) {φ : ℝ → ℝ}
    (hφ : Tendsto φ l (𝓝 0)) (hq : Tendsto (fun s => P.q s * φ s) l (𝓝 0))
    {X Y : ℝ} (hu : X ^ 2 + Y ^ 2 = 1)
    (hx : ∀ s, P.vx s = X * cos (φ s) + Y * sin (φ s))
    (hy : ∀ s, P.vy s = Y * cos (φ s) - X * sin (φ s)) : P.follows X Y l := by
  have hvx (s : ℝ) : X * P.vx s + Y * P.vy s = cos (φ s) := by
    rw [hx, hy]
    linear_combination cos (φ s) * hu
  have hvy (s : ℝ) : X * P.vy s - Y * P.vx s = -sin (φ s) := by
    rw [hx, hy]
    linear_combination -sin (φ s) * hu
  have hpx (s : ℝ) : X * P.x s + Y * P.y s =
      (b / n (P.r s)) * (P.q s * cos (φ s) + sin (φ s)) := by
    rw [(P.position_formula s).1, (P.position_formula s).2, ← hvx,
      show sin (φ s) = -(X * P.vy s - Y * P.vx s) by rw [hvy, neg_neg]]
    ring
  have hpy (s : ℝ) : X * P.y s - Y * P.x s =
      (b / n (P.r s)) * (cos (φ s) - P.q s * sin (φ s)) := by
    rw [(P.position_formula s).1, (P.position_formula s).2, ← hvx,
      show sin (φ s) = -(X * P.vy s - Y * P.vx s) by rw [hvy, neg_neg]]
    ring
  have hr : Tendsto P.r l atTop := by
    rcases hl with rfl | rfl
    · exact P.escapes.1
    · exact P.escapes.2
  have hb : Tendsto (fun s => b / n (P.r s)) l (𝓝 b) := by
    simpa only [Function.comp_def, div_one] using!
      (tendsto_const_nhds (x := b)).div (hn.comp hr) one_ne_zero
  have hc : Tendsto (fun s => cos (φ s)) l (𝓝 1) := by
    simpa only [Real.cos_zero, Function.comp_def] using (Real.continuous_cos.tendsto _).comp hφ
  have hs : Tendsto (fun s => sin (φ s)) l (𝓝 0) := by
    simpa only [Real.sin_zero, Function.comp_def] using (Real.continuous_sin.tendsto _).comp hφ
  have ht : Tendsto (fun s => P.q s * sin (φ s)) l (𝓝 0) := by
    have hz : Tendsto (fun s => |P.q s * φ s|) l (𝓝 0) := by simpa using hq.abs
    apply squeeze_zero_norm' _ hz
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · rw [funext hx]
    simpa using (hc.const_mul X).add (hs.const_mul Y)
  · rw [funext hy]
    simpa using (hc.const_mul Y).sub (hs.const_mul X)
  · simp_rw [hpx]
    rcases hl with rfl | rfl
    · exact hb.pos_mul_atBot E.hb ((P.q_ranges.2.1.atBot_mul_pos zero_lt_one hc).atBot_add hs)
    · exact hb.pos_mul_atTop E.hb ((P.q_ranges.2.2.1.atTop_mul_pos zero_lt_one hc).atTop_add hs)
  · simp_rw [hpy]
    simpa only [sub_zero, mul_one] using! hb.mul (hc.sub ht)

/-- Both oriented lines have the same distance b from the centre. -/
theorem asymptotes (hn : Tendsto n atTop (𝓝 1)) :
    ∃ X Y : ℝ, P.follows X Y atBot ∧
      P.follows (X * cos E.angle + Y * sin E.angle)
        (Y * cos E.angle - X * sin E.angle) atTop := by
  obtain ⟨X, Y, hu, hx, hy⟩ := P.direction
  refine ⟨X, Y, P.follows_of_phase hn (.inl rfl) P.turn_limits.1
    ((E.phase_product_bot hn).comp P.q_ranges.2.1) hu hx hy, ?_⟩
  have ht : Tendsto (fun s => P.turn s - E.angle) atTop (𝓝 0) := by
    simpa using P.turn_limits.2.sub_const E.angle
  have hq : Tendsto (fun s => P.q s * (P.turn s - E.angle)) atTop (𝓝 0) := by
    refine ((E.phase_product_top hn).comp P.q_ranges.2.2.1).congr fun s => ?_
    simp only [Function.comp_def, turn]
    ring
  refine P.follows_of_phase hn (.inr rfl) ht hq ?_ ?_ ?_
  · linear_combination (X ^ 2 + Y ^ 2) * Real.sin_sq_add_cos_sq E.angle + hu
  · intro s
    rw [hx, Real.cos_sub, Real.sin_sub]
    linear_combination -(X * cos (P.turn s) + Y * sin (P.turn s)) * Real.sin_sq_add_cos_sq E.angle
  · intro s
    rw [hy, Real.cos_sub, Real.sin_sub]
    linear_combination -(Y * cos (P.turn s) - X * sin (P.turn s)) * Real.sin_sq_add_cos_sq E.angle

end Ray
end SeedCore.V5.B5Bend
end
