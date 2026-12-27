import SeedCore.V5.Optics.B5BendCriterion
import Mathlib.Analysis.Calculus.LHopital

/-!
# Physical asymptotes and rigid-motion classification

Even without monotonicity of the optical radius, any two-ended solution
differs from the constructed solution by an arclength translation and a
rotation. Both transverse asymptotes of the actual positions are then at
distance b. No rate of convergence to the limiting index is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

namespace SimpleTurn

variable {n dn : ℝ → ℝ} {b : ℝ} (F : SimpleTurn n dn b)

theorem normalized_radical :
    Tendsto (fun w => w * F.factor (F.R w) / F.R w) atTop (𝓝 1) := by
  have hn := F.normalized.comp F.R_top
  have hz : Tendsto (fun w => b / F.R w) atTop (𝓝 0) := tendsto_const_nhds.div_atTop F.R_top
  have h := ((hn.pow 2).sub (hz.pow 2)).sqrt
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hp := F.R_pos w
  have hh : 0 < w * F.factor (F.R w) / F.R w :=
    div_pos (mul_pos hw (F.factor_pos (F.R_ge w))) hp
  rw [← Real.sqrt_sq hh.le]
  congr 1
  rw [div_pow, div_pow, F.identity, opticalRadius, mul_pow]
  field_simp

theorem transverse_limit :
    Tendsto (fun w => F.R w * sin (F.half - F.primitive w)) atTop (𝓝 b) := by
  let f := fun w => sin (F.half - F.primitive w)
  let g := fun w => (F.R w)⁻¹
  let df := fun w => cos (F.half - F.primitive w) * (-F.polar w)
  let dg := fun w => -(2 * w) / F.R w ^ 2
  have hf (w : ℝ) : HasDerivAt f (df w) w :=
    ((primitive_deriv F.polar_cont w).const_sub F.half).sin
  have hg (w : ℝ) : HasDerivAt g (dg w) w :=
    (F.R_deriv w).inv (F.R_pos w).ne'
  have hg' : ∀ᶠ w in atTop, dg w ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    exact div_ne_zero (neg_ne_zero.mpr (mul_pos two_pos hw).ne') (sq_pos_of_pos (F.R_pos w)).ne'
  have ht : Tendsto (fun w => F.half - F.primitive w) atTop (𝓝 0) := by
    simpa using F.primitive_top.const_sub F.half
  have hft : Tendsto f atTop (𝓝 0) := by simpa using! ((Real.continuous_sin.tendsto _).comp ht)
  have hgt : Tendsto g atTop (𝓝 0) := tendsto_inv_atTop_zero.comp F.R_top
  have hc : Tendsto (fun w => cos (F.half - F.primitive w)) atTop (𝓝 1) := by
    simpa using! (Real.continuous_cos.tendsto _).comp ht
  have hdiv : Tendsto (fun w => df w / dg w) atTop (𝓝 b) := by
    have hl := (hc.const_mul b).div F.normalized_radical one_ne_zero
    rw [mul_one, div_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have hr := F.R_pos w
    have hp := F.factor_pos (F.R_ge w)
    change b * cos (F.half - F.primitive w) / (w * F.factor (F.R w) / F.R w) = _
    unfold df dg polar
    field_simp
  have h := HasDerivAt.lhopital_zero_atTop (Eventually.of_forall hf)
    (Eventually.of_forall hg) hg' hft hgt hdiv
  refine h.congr fun w => ?_
  unfold g f
  rw [div_inv_eq_mul, mul_comm]

theorem longitudinal_limit :
    Tendsto (fun w => F.R w * cos (F.half - F.primitive w)) atTop atTop := by
  have ht : Tendsto (fun w => F.half - F.primitive w) atTop (𝓝 0) := by
    simpa using F.primitive_top.const_sub F.half
  exact F.R_top.atTop_mul_pos zero_lt_one (by simpa using! (Real.continuous_cos.tendsto _).comp ht)

theorem outgoing :
    Tendsto F.vx atTop (𝓝 (sin F.half)) ∧ Tendsto F.vy atTop (𝓝 (cos F.half)) ∧
    Tendsto (fun s => sin F.half * F.x s + cos F.half * F.y s) atTop atTop ∧
    Tendsto (fun s => sin F.half * F.y s - cos F.half * F.x s) atTop (𝓝 b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
      mul_zero, mul_one, zero_add] using! ((Real.continuous_cos.tendsto _).comp F.tangent_top)
  · simpa only [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero,
      mul_one, zero_sub, neg_neg] using! ((Real.continuous_sin.tendsto _).comp F.tangent_top).neg
  · refine (F.longitudinal_limit.comp F.coord_top).congr fun s => ?_
    simp only [Function.comp_def, x, y, r, polarPhase, Real.cos_sub]
    ring
  · refine (F.transverse_limit.comp F.coord_top).congr fun s => ?_
    simp only [Function.comp_def, x, y, r, polarPhase, Real.sin_sub]
    ring

theorem incoming :
    Tendsto F.vx atBot (𝓝 (sin F.half)) ∧ Tendsto F.vy atBot (𝓝 (-cos F.half)) ∧
    Tendsto (fun s => sin F.half * F.x s + (-cos F.half) * F.y s) atBot atBot ∧
    Tendsto (fun s => sin F.half * F.y s - (-cos F.half) * F.x s) atBot (𝓝 b) := by
  have hc := tendsto_neg_atBot_atTop.comp F.coord_bot
  have ht : Tendsto F.tangentPhase atBot (𝓝 (π / 2 - F.half)) := by
    rw [show π / 2 - F.half = -F.half - -(π / 2) by ring]
    exact F.tangent_bot
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul,
      one_mul, zero_add] using! ((Real.continuous_cos.tendsto _).comp ht)
  · simpa only [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul,
      one_mul, sub_zero] using! ((Real.continuous_sin.tendsto _).comp ht).neg
  · refine (tendsto_neg_atTop_atBot.comp (F.longitudinal_limit.comp hc)).congr fun s => ?_
    simp only [Function.comp_def, x, y, r, polarPhase, F.R_neg, F.primitive_neg,
      Real.cos_sub, Real.sin_neg, Real.cos_neg]
    ring
  · refine (F.transverse_limit.comp hc).congr fun s => ?_
    simp only [Function.comp_def, x, y, r, polarPhase, F.R_neg, F.primitive_neg,
      Real.sin_sub, Real.sin_neg, Real.cos_neg]
    ring

end SimpleTurn
end SeedCore.V5.B5Bend

namespace SeedCore.V5.B5Bend.Escape

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

variable {n dn : ℝ → ℝ} {wall b : ℝ} (P : Escape n dn wall b) (F : SimpleTurn n dn b)

def X (s : ℝ) : ℝ := P.x s / P.r s
def Y (s : ℝ) : ℝ := P.y s / P.r s

theorem unit_radius (s : ℝ) : P.X s ^ 2 + P.Y s ^ 2 = 1 := by
  have hr : 0 < P.r s := (P.law s).1
  have h : P.r s ^ 2 = P.x s ^ 2 + P.y s ^ 2 := Real.sq_sqrt (by positivity)
  rw [X, Y, div_pow, div_pow, ← add_div, ← h, div_self (sq_pos_of_pos hr).ne']

theorem polar_derivatives (s : ℝ) :
    HasDerivAt P.X (b / (P.r s * opticalRadius n (P.r s)) * P.Y s) s ∧
    HasDerivAt P.Y (-(b / (P.r s * opticalRadius n (P.r s)) * P.X s)) s := by
  have hr : 0 < P.r s := (P.law s).1
  have hn : n (P.r s) ≠ 0 := (P.law s).2.1
  have h : P.r s ^ 2 = P.x s ^ 2 + P.y s ^ 2 := Real.sq_sqrt (by positivity)
  have hc : n (P.r s) * (P.x s * P.vy s - P.y s * P.vx s) = -b :=
    (fermat_bouguer_conserved P.law s 0).trans P.impact
  constructor
  · refine ((P.law s).2.2.1.div (P.r_deriv s) hr.ne').congr_deriv ?_
    rw [speed, Y, opticalRadius]
    field_simp
    linear_combination n (P.r s) * P.vx s * h - P.y s * hc
  · refine ((P.law s).2.2.2.1.div (P.r_deriv s) hr.ne').congr_deriv ?_
    rw [speed, X, opticalRadius]
    field_simp
    linear_combination n (P.r s) * P.vy s * h + P.x s * hc

/-- All two-ended solutions agree with the explicit one up to translation
in arclength and rotation of the plane. -/
theorem rigid :
    ∃ T U V : ℝ, T = F.clock (P.signed F 0) ∧ U ^ 2 + V ^ 2 = 1 ∧
      (∀ s, P.x s = U * F.x (s + T) - V * F.y (s + T)) ∧
      (∀ s, P.y s = V * F.x (s + T) + U * F.y (s + T)) ∧
      (∀ s, P.vx s = U * F.vx (s + T) - V * F.vy (s + T)) ∧
      (∀ s, P.vy s = V * F.vx (s + T) + U * F.vy (s + T)) := by
  let T := F.clock (P.signed F 0)
  let φ := fun s => F.polarPhase (s + T)
  have hr (s : ℝ) : P.r s = F.r (s + T) := P.radial_translation F s
  have hd (s : ℝ) : HasDerivAt φ (b / (P.r s * opticalRadius n (P.r s))) s := by
    refine ((F.polarPhase_deriv (s + T)).comp s ((hasDerivAt_id s).add_const T)).congr_deriv ?_
    rw [hr, mul_one]
  let f := fun s => P.X s * sin (φ s) + P.Y s * cos (φ s)
  let g := fun s => P.Y s * sin (φ s) - P.X s * cos (φ s)
  have d₁ (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨hu, hv⟩ := P.polar_derivatives s
    refine ((hu.mul (hd s).sin).add (hv.mul (hd s).cos)).congr_deriv ?_
    ring
  have d₂ (s : ℝ) : HasDerivAt g 0 s := by
    obtain ⟨hu, hv⟩ := P.polar_derivatives s
    refine ((hv.mul (hd s).sin).sub (hu.mul (hd s).cos)).congr_deriv ?_
    ring
  have hf (s : ℝ) : f s = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (d₁ t).differentiableAt) (fun t => (d₁ t).deriv) s 0
  have hg (s : ℝ) : g s = g 0 :=
    is_const_of_deriv_eq_zero (fun t => (d₂ t).differentiableAt) (fun t => (d₂ t).deriv) s 0
  have hx (s : ℝ) : P.x s = f 0 * F.x (s + T) - g 0 * F.y (s + T) := by
    have hh : 0 < P.r s := (P.law s).1
    rw [← hf s, ← hg s, SimpleTurn.x, SimpleTurn.y, ← hr]
    unfold f g X Y φ
    field_simp
    linear_combination -P.x s * Real.sin_sq_add_cos_sq (F.polarPhase (s + T))
  have hy (s : ℝ) : P.y s = g 0 * F.x (s + T) + f 0 * F.y (s + T) := by
    have hh : 0 < P.r s := (P.law s).1
    rw [← hf s, ← hg s, SimpleTurn.x, SimpleTurn.y, ← hr]
    unfold f g X Y φ
    field_simp
    linear_combination -P.y s * Real.sin_sq_add_cos_sq (F.polarPhase (s + T))
  refine ⟨T, f 0, g 0, rfl, ?_, hx, hy, ?_, ?_⟩
  · unfold f g
    linear_combination (P.X 0 ^ 2 + P.Y 0 ^ 2) * Real.sin_sq_add_cos_sq (φ 0) + P.unit_radius 0
  · intro s
    have h := (P.law s).2.2.1
    rw [funext hx] at h
    obtain ⟨hu, hv⟩ := F.velocities (s + T)
    have h' := ((hu.const_mul (f 0)).sub (hv.const_mul (g 0))).comp s
      ((hasDerivAt_id s).add_const T)
    rw [mul_one] at h'
    exact h.unique h'
  · intro s
    have h := (P.law s).2.2.2.1
    rw [funext hy] at h
    obtain ⟨hu, hv⟩ := F.velocities (s + T)
    have h' := ((hu.const_mul (g 0)).add (hv.const_mul (f 0))).comp s
      ((hasDerivAt_id s).add_const T)
    rw [mul_one] at h'
    exact h.unique h'

/-- The oriented asymptote concerns position as well as velocity. -/
def follows (A B : ℝ) (l : Filter ℝ) : Prop :=
  A ^ 2 + B ^ 2 = 1 ∧ Tendsto P.vx l (𝓝 A) ∧ Tendsto P.vy l (𝓝 B) ∧
  Tendsto (fun s => A * P.x s + B * P.y s) l l ∧
  Tendsto (fun s => A * P.y s - B * P.x s) l (𝓝 b)

theorem follows_of_rotation {T U V : ℝ} (hu : U ^ 2 + V ^ 2 = 1)
    (hx : ∀ s, P.x s = U * F.x (s + T) - V * F.y (s + T))
    (hy : ∀ s, P.y s = V * F.x (s + T) + U * F.y (s + T))
    (hv : ∀ s, P.vx s = U * F.vx (s + T) - V * F.vy (s + T))
    (hw : ∀ s, P.vy s = V * F.vx (s + T) + U * F.vy (s + T))
    {l : Filter ℝ} (ht : Tendsto (fun s => s + T) l l) {A B : ℝ}
    (h₀ : A ^ 2 + B ^ 2 = 1)
    (h : Tendsto F.vx l (𝓝 A) ∧ Tendsto F.vy l (𝓝 B) ∧
      Tendsto (fun s => A * F.x s + B * F.y s) l l ∧
      Tendsto (fun s => A * F.y s - B * F.x s) l (𝓝 b)) :
    P.follows (U * A - V * B) (V * A + U * B) l := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (A ^ 2 + B ^ 2) * hu + h₀
  · rw [funext hv]
    exact ((h₁.comp ht).const_mul U).sub ((h₂.comp ht).const_mul V)
  · rw [funext hw]
    exact ((h₁.comp ht).const_mul V).add ((h₂.comp ht).const_mul U)
  · refine (h₃.comp ht).congr fun s => ?_
    simp only [Function.comp_def, hx, hy]
    linear_combination -(A * F.x (s + T) + B * F.y (s + T)) * hu
  · refine (h₄.comp ht).congr fun s => ?_
    simp only [Function.comp_def, hx, hy]
    linear_combination -(A * F.y (s + T) - B * F.x (s + T)) * hu

theorem asymptotes :
    let δ := 2 * F.half - π
    ∃ A B : ℝ, P.follows A B atBot ∧
      P.follows (A * cos δ + B * sin δ) (B * cos δ - A * sin δ) atTop := by
  intro δ
  obtain ⟨T, U, V, _, hu, hx, hy, hv, hw⟩ := P.rigid F
  have ht : Tendsto (fun s => s + T) atBot atBot := tendsto_id.atBot_add tendsto_const_nhds
  have ht' : Tendsto (fun s => s + T) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
  have hi := P.follows_of_rotation F hu hx hy hv hw ht
    (show sin F.half ^ 2 + (-cos F.half) ^ 2 = 1 by rw [neg_sq, Real.sin_sq_add_cos_sq])
    F.incoming
  have ho := P.follows_of_rotation F hu hx hy hv hw ht' (Real.sin_sq_add_cos_sq F.half)
    F.outgoing
  have hd : sin F.half * cos δ + (-cos F.half) * sin δ = sin F.half := by
    rw [neg_mul, ← sub_eq_add_neg, ← Real.sin_sub,
      show F.half - δ = π - F.half by unfold δ; ring, Real.sin_pi_sub]
  have he : (-cos F.half) * cos δ - sin F.half * sin δ = cos F.half := by
    have hh := Real.cos_sub F.half δ
    rw [show F.half - δ = π - F.half by unfold δ; ring, Real.cos_pi_sub] at hh
    linarith
  refine ⟨_, _, hi, ?_⟩
  convert ho using 1
  · linear_combination U * hd - V * he
  · linear_combination V * hd + U * he

end SeedCore.V5.B5Bend.Escape
