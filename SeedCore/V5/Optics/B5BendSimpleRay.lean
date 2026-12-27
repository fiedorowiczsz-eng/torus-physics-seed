import SeedCore.V5.Optics.B5BendSimple
import SeedCore.V5.Optics.B5BendEscape

/-!
# Complete arclength solution at a simple outermost root

The spatial polar sweep provides a primitive. Its difference with arctan q
is the signed rotation of the tangent. The improper limit makes sense
even for exterior indices with rapidly oscillating derivatives.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

theorem vanishing_product {f g : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a)
    (hz : f a = 0) (hg : ContinuousAt g a) : HasDerivAt (fun t => f t * g t) (d * g a) a := by
  have h := hf.tendsto_slope.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)
  rw [slope_fun_def_field] at h
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  refine h.congr fun t => ?_
  simp only [hz, zero_mul, sub_zero]
  ring

namespace SimpleTurn

variable {n dn : ℝ → ℝ} {b : ℝ} (F : SimpleTurn n dn b)

def r (s : ℝ) : ℝ := F.R (F.coord s)
def q (s : ℝ) : ℝ := F.coord s * F.factor (F.r s) / b

theorem r_ge (s : ℝ) : F.a ≤ F.r s := F.R_ge _

theorem r_pos (s : ℝ) : 0 < F.r s := F.R_pos _

theorem r_bot : Tendsto F.r atBot atTop := F.R_bot.comp F.coord_bot

theorem r_top : Tendsto F.r atTop atTop := F.R_top.comp F.coord_top

theorem q_bot : Tendsto F.q atBot atBot :=
  (F.coord_bot.atBot_mul_atTop₀ (F.factor_top.comp F.r_bot)).atBot_div_const F.hb

theorem q_top : Tendsto F.q atTop atTop :=
  (F.coord_top.atTop_mul_atTop₀ (F.factor_top.comp F.r_top)).atTop_div_const F.hb

theorem r_deriv (s : ℝ) : HasDerivAt F.r (b * F.q s / opticalRadius n (F.r s)) s := by
  refine ((F.R_deriv _).comp s (F.coord_deriv s)).congr_deriv ?_
  rw [q, mul_div_cancel₀ _ F.hb.ne']
  change 2 * F.coord s * (F.factor (F.r s) / (2 * opticalRadius n (F.r s))) =
    F.coord s * F.factor (F.r s) / opticalRadius n (F.r s)
  ring

theorem opt_square (s : ℝ) :
    opticalRadius n (F.r s) ^ 2 = b ^ 2 * (1 + F.q s ^ 2) := by
  rw [mul_add, mul_one, ← mul_pow, q, mul_div_cancel₀ _ F.hb.ne']
  have h : (F.coord s * F.factor (F.r s)) ^ 2 = opticalRadius n (F.r s) ^ 2 - b ^ 2 :=
    F.identity _
  linarith

theorem opt_eq (s : ℝ) : opticalRadius n (F.r s) = b * scale (F.q s) := by
  have h : opticalRadius n (F.r s) ^ 2 = (b * scale (F.q s)) ^ 2 := by
    rw [F.opt_square, mul_pow, scale_sq]
  nlinarith [F.opt_pos (F.r_ge s), mul_pos F.hb (scale_pos (F.q s))]

theorem q_deriv (s : ℝ) : HasDerivAt F.q (slope n dn (F.r s) / b) s := by
  have hb := F.hb
  have hr := F.r_ge s
  have ho := F.opt_pos hr
  by_cases hw : F.coord s = 0
  · have hc : ContinuousAt (fun t => F.factor (F.r t)) s :=
      (F.factor_cont hr).comp (F.r_deriv s).continuousAt
    refine ((vanishing_product (F.coord_deriv s) hw hc).div_const b).congr_deriv ?_
    have hp := F.simple
    change F.factor (F.r s) / (2 * opticalRadius n (F.r s)) * F.factor (F.r s) / b = _
    rw [show F.r s = F.a by rw [r, hw, F.R_zero], F.contact, F.factor_at,
      div_mul_eq_mul_div₀, ← sq, Real.sq_sqrt (by positivity)]
    field_simp
  have hq : F.q s ≠ 0 := div_ne_zero (mul_ne_zero hw (F.factor_pos hr).ne') hb.ne'
  have hc : DifferentiableAt ℝ (fun t => F.factor (F.r t)) s :=
    (F.factor_diff (show F.a < F.r s from F.R_gt hw)).comp s (F.r_deriv s).differentiableAt
  have hd : DifferentiableAt ℝ F.q s :=
    ((F.coord_deriv s).differentiableAt.mul hc).div_const _
  have hx := (F.square_deriv hr).comp s (F.r_deriv s)
  have hy := ((hd.hasDerivAt.pow 2).const_add 1).const_mul (b ^ 2)
  have he : (fun t => opticalRadius n (F.r t) ^ 2) = fun t => b ^ 2 * (1 + F.q t ^ 2) :=
    funext F.opt_square
  have hx' : HasDerivAt (fun t => opticalRadius n (F.r t) ^ 2)
      (2 * opticalRadius n (F.r s) * slope n dn (F.r s) * (b * F.q s / opticalRadius n (F.r s))) s := hx
  rw [he] at hx'
  have hh := hx'.unique hy
  norm_num at hh
  refine hd.hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (show 2 * b * F.q s ≠ 0 by positivity)
  field_simp at hh ⊢
  linarith

def half : ℝ := ∫ r in Ioi F.a, polarDensity n b r

def primitive (w : ℝ) : ℝ := ∫ t in (0 : ℝ)..w, F.polar t

theorem primitive_neg (w : ℝ) : F.primitive (-w) = -F.primitive w := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := w) F.polar
  simp only [polar_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-w)] at h
  unfold primitive
  rw [h, neg_neg]

theorem primitive_top : Tendsto F.primitive atTop (𝓝 F.half) := by
  rw [half, F.radial_half]
  exact intervalIntegral_tendsto_integral_Ioi 0 F.polar_integrable.integrableOn tendsto_id

theorem primitive_bot : Tendsto F.primitive atBot (𝓝 (-F.half)) := by
  simpa only [Function.comp_def, F.primitive_neg, neg_neg] using
    (F.primitive_top.comp tendsto_neg_atBot_atTop).neg

def polarPhase (s : ℝ) : ℝ := F.primitive (F.coord s)
def tangentPhase (s : ℝ) : ℝ := F.polarPhase s - arctan (F.q s)

theorem polarPhase_deriv (s : ℝ) :
    HasDerivAt F.polarPhase (b / (F.r s * opticalRadius n (F.r s))) s := by
  have hh := F.factor_pos (F.r_ge s)
  have hp := F.r_pos s
  have ho := F.opt_pos (F.r_ge s)
  refine ((primitive_deriv F.polar_cont _).comp s (F.coord_deriv s)).congr_deriv ?_
  change 2 * b / (F.r s * F.factor (F.r s)) *
    (F.factor (F.r s) / (2 * opticalRadius n (F.r s))) = _
  field_simp

theorem tangentPhase_deriv (s : ℝ) :
    HasDerivAt F.tangentPhase (-b * dn (F.r s) / (n (F.r s) ^ 2 * F.r s)) s := by
  have hs : 1 + F.q s ^ 2 = opticalRadius n (F.r s) ^ 2 / b ^ 2 := by
    rw [F.opt_square, mul_div_cancel_left₀ _ (sq_pos_of_pos F.hb).ne']
  refine ((F.polarPhase_deriv s).sub (F.q_deriv s).arctan).congr_deriv ?_
  rw [hs, opticalRadius, slope]
  field_simp [F.hb.ne', (F.r_pos s).ne', (F.index_pos (F.r_ge s)).ne']
  ring

theorem tangent_bot : Tendsto F.tangentPhase atBot (𝓝 (-F.half - -(π / 2))) :=
  (F.primitive_bot.comp F.coord_bot).sub
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp F.q_bot)

theorem tangent_top : Tendsto F.tangentPhase atTop (𝓝 (F.half - π / 2)) :=
  (F.primitive_top.comp F.coord_top).sub
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp F.q_top)

def x (s : ℝ) : ℝ := F.r s * sin (F.polarPhase s)
def y (s : ℝ) : ℝ := F.r s * cos (F.polarPhase s)
def vx (s : ℝ) : ℝ := cos (F.tangentPhase s)
def vy (s : ℝ) : ℝ := -sin (F.tangentPhase s)

theorem unit (s : ℝ) : F.vx s ^ 2 + F.vy s ^ 2 = 1 := by
  rw [vx, vy, neg_sq, add_comm, Real.sin_sq_add_cos_sq]

theorem position (s : ℝ) : √(F.x s ^ 2 + F.y s ^ 2) = F.r s := by
  rw [x, y, mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq (F.r_pos s).le]

theorem front (s : ℝ) :
    sin (F.polarPhase s) = b / opticalRadius n (F.r s) *
      (sin (F.tangentPhase s) + F.q s * cos (F.tangentPhase s)) ∧
    cos (F.polarPhase s) = b / opticalRadius n (F.r s) *
      (cos (F.tangentPhase s) - F.q s * sin (F.tangentPhase s)) := by
  have h : F.polarPhase s = F.tangentPhase s + arctan (F.q s) := by
    rw [tangentPhase, sub_add_cancel]
  rw [h, F.opt_eq, Real.sin_add, Real.cos_add, Real.sin_arctan, Real.cos_arctan,
    show √(1 + F.q s ^ 2) = scale (F.q s) by rfl]
  constructor <;> field_simp [F.hb.ne', (scale_pos (F.q s)).ne']

theorem velocities (s : ℝ) :
    HasDerivAt F.x (F.vx s) s ∧ HasDerivAt F.y (F.vy s) s := by
  have hr := F.r_deriv s
  have hp := F.polarPhase_deriv s
  have h₁ := F.r_pos s
  have h₂ := F.hb
  have h₃ := scale_pos (F.q s)
  constructor
  · refine (hr.mul hp.sin).congr_deriv ?_
    rw [vx, tangentPhase, Real.cos_sub, Real.sin_arctan, Real.cos_arctan, F.opt_eq,
      show √(1 + F.q s ^ 2) = scale (F.q s) by rfl]
    field_simp
    ring
  · refine (hr.mul hp.cos).congr_deriv ?_
    rw [vy, tangentPhase, Real.sin_sub, Real.sin_arctan, Real.cos_arctan, F.opt_eq,
      show √(1 + F.q s ^ 2) = scale (F.q s) by rfl]
    field_simp
    ring

theorem momentum_derivatives (s : ℝ) :
    HasDerivAt (fun t => n (F.r t) * F.vx t) (dn (F.r s) / F.r s * F.x s) s ∧
    HasDerivAt (fun t => n (F.r t) * F.vy t) (dn (F.r s) / F.r s * F.y s) s := by
  have hr := F.r_pos s
  have hi := F.index_pos (F.r_ge s)
  have hn := (F.smooth _ (F.r_ge s)).comp s (F.r_deriv s)
  have ht := F.tangentPhase_deriv s
  constructor
  · refine (hn.mul ht.cos).congr_deriv ?_
    rw [x, (F.front s).1, opticalRadius, Function.comp_apply]
    field_simp
    ring
  · refine (hn.mul ht.sin.neg).congr_deriv ?_
    rw [y, (F.front s).2, opticalRadius, Function.comp_apply, Pi.neg_apply]
    field_simp
    ring

theorem law : IsFermatSphericalRay n dn F.x F.y F.vx F.vy := by
  intro s
  dsimp only
  simp_rw [F.position]
  exact ⟨F.r_pos s, (F.index_pos (F.r_ge s)).ne', (F.velocities s).1, (F.velocities s).2,
    F.momentum_derivatives s⟩

theorem initial :
    F.x 0 = 0 ∧ F.y 0 = F.a ∧ F.vx 0 = 1 ∧ F.vy 0 = 0 := by
  simp [x, y, vx, vy, tangentPhase, polarPhase, q, r, primitive]

theorem impact : opticalAngularMomentum n F.x F.y F.vx F.vy 0 = -b := by
  obtain ⟨hx, hy, hv, hw⟩ := F.initial
  rw [opticalAngularMomentum, F.position, r, F.coord_zero, F.R_zero, hx, hy, hv, hw]
  have h : F.a * n F.a = b := F.contact
  linear_combination -h

def solution {wall : ℝ} (hw : wall < F.a) : Escape n dn wall b where
  x := F.x
  y := F.y
  vx := F.vx
  vy := F.vy
  law := F.law
  exterior := fun s => (F.position s).symm ▸ hw.trans_le (F.r_ge s)
  unit := F.unit
  impact := F.impact
  incoming := by simp_rw [F.position]; exact F.r_bot
  outgoing := by simp_rw [F.position]; exact F.r_top

def rate (s : ℝ) : ℝ := F.vy s * deriv F.vx s - F.vx s * deriv F.vy s

theorem rotation (s : ℝ) : HasDerivAt F.tangentPhase (F.rate s) s := by
  have h := F.tangentPhase_deriv s
  refine h.congr_deriv ?_
  rw [rate, vx, vy, show deriv F.vx s = _ from h.cos.deriv,
    show deriv F.vy s = _ from h.sin.neg.deriv]
  linear_combination -(-b * dn (F.r s) / (n (F.r s) ^ 2 * F.r s)) *
    Real.sin_sq_add_cos_sq (F.tangentPhase s)

theorem rate_eq (s : ℝ) : F.rate s = -b * dn (F.r s) / (n (F.r s) ^ 2 * F.r s) :=
  (F.rotation s).unique (F.tangentPhase_deriv s)

theorem rate_cont : Continuous F.rate := by
  have hr : Continuous F.r := F.R_cont.comp F.coord_cont
  have hd : Continuous (fun t => dn (F.r t)) := F.cont.comp_continuous hr (fun t => F.r_ge t)
  have hi : Continuous (fun t => n (F.r t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (F.smooth _ (F.r_ge t)).continuousAt.comp (F.r_deriv t).continuousAt
  rw [funext F.rate_eq]
  exact (hd.const_mul _).div ((hi.pow 2).mul hr) (fun s =>
    (mul_pos (sq_pos_of_pos (F.index_pos (F.r_ge s))) (F.r_pos s)).ne')

theorem scattering_limit {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l atBot) (hv : Tendsto v l atTop) :
    Tendsto (fun i => ∫ s in u i..v i, F.rate s) l
      (𝓝 (2 * (∫ t in Ioi F.a, polarDensity n b t) - π)) := by
  have he (i : ι) : (∫ s in u i..v i, F.rate s) = F.tangentPhase (v i) - F.tangentPhase (u i) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => F.rotation s)
      (F.rate_cont.intervalIntegrable _ _)
  simp_rw [he]
  rw [show 2 * (∫ t in Ioi F.a, polarDensity n b t) - π =
    (F.half - π / 2) - (-F.half - -(π / 2)) by unfold half; ring]
  exact (F.tangent_top.comp hv).sub (F.tangent_bot.comp hu)

end SimpleTurn
end SeedCore.V5.B5Bend
