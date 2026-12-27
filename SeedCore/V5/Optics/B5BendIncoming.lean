import SeedCore.V5.Optics.B5BendIncident
import Mathlib.Analysis.Calculus.LHopital

/-!
# Scattering data on the incoming line

The transverse coordinate b is prescribed at negative infinity. Neither
angular momentum nor unit speed nor any outgoing data are imposed.
A zero-over-zero derivative comparison identifies the physical angular
momentum. The arclength equations then give the complete scattering map.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_UnifiedEYMHPlebanski

/-- A solution incident along the oriented line y=b, x increasing. -/
structure Incidence (n dn : ℝ → ℝ) (b : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  vx : ℝ → ℝ
  vy : ℝ → ℝ
  law : IsFermatSphericalRay n dn x y vx vy
  left : Tendsto x atBot atBot
  height : Tendsto y atBot (𝓝 b)
  forward : Tendsto vx atBot (𝓝 1)
  transverse : Tendsto vy atBot (𝓝 0)

namespace Incidence

variable {n dn : ℝ → ℝ} {b : ℝ} (P : Incidence n dn b)

def r (t : ℝ) : ℝ := √(P.x t ^ 2 + P.y t ^ 2)

theorem incoming : Tendsto P.r atBot atTop := by
  refine tendsto_atTop_mono (fun t => (neg_le_abs (P.x t)).trans ?_)
    (tendsto_neg_atBot_atTop.comp P.left)
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- The product x vy cannot be discarded merely from vy tending to zero.
Instead, compare the derivatives of y/x and 1/x. -/
theorem impact (hn : Tendsto n atTop (𝓝 1)) (s : ℝ) :
    opticalAngularMomentum n P.x P.y P.vx P.vy s = -b := by
  let L := opticalAngularMomentum n P.x P.y P.vx P.vy s
  let f := fun t => P.y t / P.x t
  let g := fun t => (P.x t)⁻¹
  let df := fun t => (P.vy t * P.x t - P.y t * P.vx t) / P.x t ^ 2
  let dg := fun t => -P.vx t / P.x t ^ 2
  have hx : ∀ᶠ t in atBot, P.x t < 0 := P.left.eventually (eventually_lt_atBot 0)
  have hv : ∀ᶠ t in atBot, 0 < P.vx t := P.forward.eventually (eventually_gt_nhds zero_lt_one)
  have hf : ∀ᶠ t in atBot, HasDerivAt f (df t) t := by
    filter_upwards [hx] with t ht
    exact (P.law t).2.2.2.1.div (P.law t).2.2.1 ht.ne
  have hg : ∀ᶠ t in atBot, HasDerivAt g (dg t) t := by
    filter_upwards [hx] with t ht
    exact (P.law t).2.2.1.inv ht.ne
  have hd : ∀ᶠ t in atBot, dg t ≠ 0 := by
    filter_upwards [hx, hv] with t h₁ h₂
    exact div_ne_zero (neg_ne_zero.mpr h₂.ne') (pow_ne_zero 2 h₁.ne)
  have he : Tendsto (fun t => df t / dg t) atBot (𝓝 (-L)) := by
    have hc := (tendsto_const_nhds (x := -L)).div ((hn.comp P.incoming).mul P.forward)
      (by norm_num)
    rw [one_mul, div_one] at hc
    refine hc.congr' ?_
    filter_upwards [hx, hv] with t h₁ h₂
    have hm : n (P.r t) * (P.x t * P.vy t - P.y t * P.vx t) = L :=
      fermat_bouguer_conserved P.law t s
    have h₃ : n (P.r t) ≠ 0 := (P.law t).2.1
    change -L / (n (P.r t) * P.vx t) = _
    rw [← hm]
    unfold df dg
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 h₁.ne)]
    field_simp
  have hl := HasDerivAt.lhopital_zero_atBot hf hg hd
    (P.height.div_atBot P.left) (tendsto_inv_atBot_zero.comp P.left) he
  have hy : Tendsto P.y atBot (𝓝 (-L)) := by
    refine hl.congr' ?_
    filter_upwards [hx] with t ht
    unfold f g
    rw [div_inv_eq_mul, div_mul_cancel₀ _ ht.ne]
  exact neg_eq_iff_eq_neg.mp (tendsto_nhds_unique hy P.height)

variable (E : Outer n dn b) (hn : Tendsto n atTop (𝓝 1))

include hn in
theorem early_unit :
    ∃ T, E.cut ≤ P.r T ∧ P.vx T ^ 2 + P.vy T ^ 2 = 1 := by
  let e := fun t => (n (P.r t) * P.vx t) ^ 2 + (n (P.r t) * P.vy t) ^ 2 - n (P.r t) ^ 2
  have hr (t : ℝ) : HasDerivAt P.r ((P.x t * P.vx t + P.y t * P.vy t) / P.r t) t := by
    obtain ⟨hp, _, hx, hy, _, _⟩ := P.law t
    refine (((hx.pow 2).add (hy.pow 2)).sqrt (Real.sqrt_pos.mp hp).ne').congr_deriv ?_
    unfold r
    norm_num
    ring
  have he (t : ℝ) (ht : E.cut ≤ P.r t) : HasDerivAt e 0 t := by
    obtain ⟨_, _, _, _, hpx, hpy⟩ := P.law t
    have hd := (E.deriv _ ht).comp t (hr t)
    refine (((hpx.pow 2).add (hpy.pow 2)).sub (hd.pow 2)).congr_deriv ?_
    unfold r
    norm_num [Function.comp_def]
    ring
  have he' : Tendsto e atBot (𝓝 0) := by
    have h := hn.comp P.incoming
    simpa only [one_mul, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, sub_self] using!
      (((h.mul P.forward).pow 2).add ((h.mul P.transverse).pow 2)).sub (h.pow 2)
  obtain ⟨T, ht⟩ := eventually_atBot.1 (P.incoming.eventually (eventually_ge_atTop E.cut))
  let f := fun s : ℝ => e (T - s ^ 2)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    refine ((he _ (ht _ (sub_le_self T (sq_nonneg s)))).comp s
      ((hasDerivAt_pow 2 s).const_sub T)).congr_deriv ?_
    rw [zero_mul]
  have hc : f = fun _ => e T := by
    funext s
    have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    simpa only [f, zero_pow (by decide : 2 ≠ 0), sub_zero] using h
  have hf : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => -s ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hT : Tendsto (fun s : ℝ => T - s ^ 2) atTop atBot := by
      simpa only [sub_eq_add_neg, add_comm] using! h.atBot_add (tendsto_const_nhds (x := T))
    exact he'.comp hT
  rw [hc] at hf
  have hz : e T = 0 := tendsto_nhds_unique tendsto_const_nhds hf
  have hi : n (P.r T) ≠ 0 := (P.law T).2.1
  refine ⟨T, ht T le_rfl, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hi)
  unfold e at hz
  linear_combination hz

private theorem translate {f : ℝ → ℝ} {a s T : ℝ} (h : HasDerivAt f a (s + T)) :
    HasDerivAt (fun t => f (t + T)) a s := by
  refine (h.comp s ((hasDerivAt_id s).add_const T)).congr_deriv ?_
  rw [mul_one]

include hn in
theorem entered : E.cut ≤ P.r 0 ∧ P.vx 0 ^ 2 + P.vy 0 ^ 2 = 1 := by
  obtain ⟨T, ht, hu⟩ := P.early_unit E hn
  let Q : Ray E :=
    { x := fun s => P.x (s + T)
      y := fun s => P.y (s + T)
      vx := fun s => P.vx (s + T)
      vy := fun s => P.vy (s + T)
      law := by
        intro s
        obtain ⟨hr, hi, hx, hy, hv, hw⟩ := P.law (s + T)
        exact ⟨hr, hi, translate hx, translate hy, translate hv, translate hw⟩
      exterior0 := by rw [zero_add]; exact ht
      speed0 := by rw [zero_add]; exact hu
      impact := by
        rw [opticalAngularMomentum, zero_add]
        exact P.impact hn T }
  have ho : E.cut < P.r (-T + T) := Q.outside (-T)
  have he : P.vx (-T + T) ^ 2 + P.vy (-T + T) ^ 2 = 1 := Q.unit (-T)
  rw [neg_add_cancel] at ho he
  exact ⟨ho.le, he⟩

def toRay (h : Tendsto n atTop (𝓝 1)) : Ray E where
  x := P.x
  y := P.y
  vx := P.vx
  vy := P.vy
  law := P.law
  exterior0 := (P.entered E h).1
  speed0 := (P.entered E h).2
  impact := P.impact h 0

theorem ext {Q : Incidence n dn b} (hx : P.x = Q.x) (hy : P.y = Q.y)
    (hu : P.vx = Q.vx) (hv : P.vy = Q.vy) : P = Q := by
  cases P
  cases Q
  congr

include hn in
theorem scattering :
    let δ := 2 * (∫ r in Ioi (E.radius 0), polarDensity n b r) - π
    (∀ s, opticalAngularMomentum n P.x P.y P.vx P.vy s = -b) ∧
    (∀ s, P.vx s ^ 2 + P.vy s ^ 2 = 1) ∧
    Tendsto P.r atTop atTop ∧ Integrable (curvature P.x P.y) ∧
    IntegrableOn (polarDensity n b) (Ioi (E.radius 0)) ∧ (∫ s, curvature P.x P.y s) = δ ∧
    Tendsto P.vx atTop (𝓝 (cos δ)) ∧ Tendsto P.vy atTop (𝓝 (-sin δ)) ∧
    Tendsto (fun s => cos δ * P.x s - sin δ * P.y s) atTop atTop ∧
    Tendsto (fun s => cos δ * P.y s + sin δ * P.x s) atTop (𝓝 b) := by
  let Q := P.toRay E hn
  obtain ⟨X, Y, hi, ho⟩ := Q.asymptotes hn
  have hx : X = 1 := tendsto_nhds_unique hi.2.1 P.forward
  have hy : Y = 0 := tendsto_nhds_unique hi.2.2.1 P.transverse
  simp only [hx, hy, one_mul, zero_mul, add_zero, zero_sub, E.polar_formula] at ho
  have he := Q.scattering_formula
  rw [Q.rate_curvature] at he
  intro δ
  refine ⟨P.impact hn, Q.unit, Q.escapes.2, he.1, he.2.1, he.2.2, ho.2.1, ho.2.2.1, ?_, ?_⟩
  · simpa only [neg_mul, ← sub_eq_add_neg] using! ho.2.2.2.1
  · simpa only [neg_mul, sub_neg_eq_add] using! ho.2.2.2.2

end Incidence

namespace Ray

variable {n dn : ℝ → ℝ} {b : ℝ} {E : Outer n dn b} (P : Ray E)

theorem forward_direction (hu : Tendsto P.vx atBot (𝓝 1)) (hv : Tendsto P.vy atBot (𝓝 0)) :
    (∀ s, P.vx s = cos (P.turn s)) ∧ ∀ s, P.vy s = -sin (P.turn s) := by
  obtain ⟨X, Y, _, hx, hy⟩ := P.direction
  have hc : Tendsto (fun s => cos (P.turn s)) atBot (𝓝 (cos 0)) :=
    (Real.continuous_cos.tendsto _).comp P.turn_limits.1
  have hs : Tendsto (fun s => sin (P.turn s)) atBot (𝓝 (sin 0)) :=
    (Real.continuous_sin.tendsto _).comp P.turn_limits.1
  have hX : X = 1 := by
    refine tendsto_nhds_unique ?_ hu
    rw [funext hx]
    simpa using (hc.const_mul X).add (hs.const_mul Y)
  have hY : Y = 0 := by
    refine tendsto_nhds_unique ?_ hv
    rw [funext hy]
    simpa using (hc.const_mul Y).sub (hs.const_mul X)
  simp only [hX, hY, one_mul, zero_mul, add_zero, zero_sub] at hx hy
  exact ⟨hx, hy⟩

theorem eq_of_incidence {Q : Ray E} (hq : P.q 0 = Q.q 0)
    (hp : Tendsto P.vx atBot (𝓝 1)) (hp' : Tendsto P.vy atBot (𝓝 0))
    (hr : Tendsto Q.vx atBot (𝓝 1)) (hr' : Tendsto Q.vy atBot (𝓝 0)) : P = Q := by
  obtain ⟨hx, hy⟩ := P.forward_direction hp hp'
  obtain ⟨hx', hy'⟩ := Q.forward_direction hr hr'
  have hu : P.vx 0 = Q.vx 0 := by rw [hx, hx', turn, turn, hq]
  have hv : P.vy 0 = Q.vy 0 := by rw [hy, hy', turn, turn, hq]
  have he : P.r 0 = Q.r 0 := by rw [← P.radius_q, hq, Q.radius_q]
  apply P.eq_of_data _ _ hu hv
  · rw [(P.position_formula _).1, (Q.position_formula _).1, hu, hv, hq, he]
  · rw [(P.position_formula _).2, (Q.position_formula _).2, hu, hv, hq, he]

end Ray

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

include E in
/-- A unique incoming scattering solution after fixing the origin of
arclength by the zero of the radial derivative. -/
theorem incident_ivp (hn : Tendsto n atTop (𝓝 1)) :
    ∃! P : Incidence n dn b, _root_.deriv P.r 0 = 0 := by
  obtain ⟨X, Y, hi, _⟩ := E.canonical.asymptotes hn
  obtain ⟨h₀, hu, hv, hx, hy⟩ := hi
  have h : X ^ 2 + (-Y) ^ 2 = 1 := by rw [neg_sq, h₀]
  let Q := E.canonical.move 0 h
  have hq : Q.q 0 = 0 := by
    rw [show Q.q 0 = E.canonical.q 0 from E.canonical.move_q 0 h]
    obtain ⟨h₁, _, _, h₂⟩ := E.canonical_data
    simp [Ray.q, Ray.proj, h₁, h₂]
  let P : Incidence n dn b :=
    { x := Q.x
      y := Q.y
      vx := Q.vx
      vy := Q.vy
      law := Q.law
      left := by simpa only [Q, Ray.move, neg_neg, add_zero] using! hx
      height := by
        simpa only [Q, Ray.move, add_zero, neg_mul, sub_eq_add_neg, add_comm] using! hy
      forward := by
        have h₁ := (hu.const_mul X).add (hv.const_mul Y)
        rw [← sq, ← sq, h₀] at h₁
        simpa only [Q, Ray.move, neg_neg, add_zero] using! h₁
      transverse := by
        have h₂ := (hu.const_mul (-Y)).add (hv.const_mul X)
        rw [show -Y * X + X * Y = 0 by ring] at h₂
        simpa only [Q, Ray.move, add_zero] using! h₂ }
  refine ⟨P, (Q.turning_acceleration hq).1, ?_⟩
  intro A hA
  let R := A.toRay E hn
  have hz : _root_.deriv R.r 0 = 0 := hA
  rw [R.radial_derivative, div_eq_zero_iff] at hz
  have hq' := (hz.resolve_right (scale_pos _).ne').trans hq.symm
  have he := R.eq_of_incidence (Q := Q) hq' A.forward A.transverse P.forward P.transverse
  exact A.ext (congrArg Ray.x he) (congrArg Ray.y he) (congrArg Ray.vx he) (congrArg Ray.vy he)

end Outer

/-- Direct PPN theorem with only the physical incoming limits in the
trajectory data. The measured angle is the principal arccosine of the
outgoing longitudinal velocity. -/
theorem ppn_from_infinity {γ M b : ℝ} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hb : 0 < b)
    (hw : 8 * (paramScale γ * M) ≤ b) :
    (∃! P : Incidence (fun r => opticalIndex γ (-M / r)) (opticalIndexRadialDeriv γ M) b,
      deriv P.r 0 = 0) ∧
    ∀ P : Incidence (fun r => opticalIndex γ (-M / r)) (opticalIndexRadialDeriv γ M) b,
      (∀ s, opticalAngularMomentum (fun r => opticalIndex γ (-M / r)) P.x P.y P.vx P.vy s = -b) ∧
      (∀ s, P.vx s ^ 2 + P.vy s ^ 2 = 1) ∧
      ∃ a U V : ℝ, b / 2 < a ∧ a * opticalIndex γ (-M / a) = b ∧
        Tendsto P.vx atTop (𝓝 U) ∧ Tendsto P.vy atTop (𝓝 V) ∧
        Tendsto (fun s => U * P.y s - V * P.x s) atTop (𝓝 b) ∧
        Integrable (curvature P.x P.y) ∧
        IntegrableOn (polarDensity (fun r => opticalIndex γ (-M / r)) b) (Ioi a) ∧
        arccos U = (∫ s, curvature P.x P.y s) ∧ arccos U < π / 2 ∧
        arccos U = 2 * (∫ r in Ioi a,
          polarDensity (fun t => opticalIndex γ (-M / t)) b r) - π ∧
        |arccos U - (∫ x, deflectionIntegrand γ M b x)| ≤
          9 * π * (paramScale γ * (M / b)) ^ 2 ∧
        |arccos U - (2 * (1 + γ) * M / b + 2 * π * (1 + γ) * (M / b) ^ 2)| ≤
          64 * π * (paramScale γ * (M / b)) ^ 3 ∧
        |(arccos U - (∫ x, deflectionFullIntegrand γ M b x)) -
          π / 2 * (1 + γ) ^ 2 * (M / b) ^ 2| ≤ 74 * π * (paramScale γ * (M / b)) ^ 3 := by
  let H := ppn_model hγ hM hb hw
  refine ⟨H.outer.incident_ivp H.normalized, fun P => ?_⟩
  let Q := P.toRay H.outer H.normalized
  obtain ⟨X, Y, U, V, hi, ho, hd⟩ := ppn_observed hγ hM hb hw Q
  have hx : X = 1 := tendsto_nhds_unique hi.2.1 P.forward
  have hy : Y = 0 := tendsto_nhds_unique hi.2.2.1 P.transverse
  simp only [hx, hy, one_mul, zero_mul, add_zero] at hd
  have he := Q.scattering_formula
  rw [Q.rate_curvature] at he
  exact ⟨P.impact H.normalized, Q.unit, H.outer.radius 0, U, V,
    H.outer.radius_gt 0, H.outer.turn_eq, ho.2.1, ho.2.2.1, ho.2.2.2.2,
    he.1, he.2.1, hd.1, hd.2.1, hd.1.trans he.2.2, hd.2.2⟩

/-- The same boundary-value problem for the isotropic Schwarzschild index. -/
theorem schwarzschild_from_infinity {M b : ℝ} (hM : 0 ≤ M) (hb : 0 < b)
    (hw : 16 * M ≤ b) :
    (∃! P : Incidence (schwIndex M) (schwIndexRadialDeriv M) b, deriv P.r 0 = 0) ∧
    ∀ P : Incidence (schwIndex M) (schwIndexRadialDeriv M) b,
      (∀ s, opticalAngularMomentum (schwIndex M) P.x P.y P.vx P.vy s = -b) ∧
      (∀ s, P.vx s ^ 2 + P.vy s ^ 2 = 1) ∧
      ∃ a U V : ℝ, b / 2 < a ∧ a * schwIndex M a = b ∧
        Tendsto P.vx atTop (𝓝 U) ∧ Tendsto P.vy atTop (𝓝 V) ∧
        Tendsto (fun s => U * P.y s - V * P.x s) atTop (𝓝 b) ∧
        Integrable (curvature P.x P.y) ∧
        IntegrableOn (polarDensity (schwIndex M) b) (Ioi a) ∧
        arccos U = (∫ s, curvature P.x P.y s) ∧ arccos U < π / 2 ∧
        arccos U = 2 * (∫ r in Ioi a, polarDensity (schwIndex M) b r) - π ∧
        |arccos U - (∫ x, deflectionIntegrand 1 M b x)| ≤ 36 * π * (M / b) ^ 2 ∧
        |arccos U - (4 * M / b + 15 * π / 4 * (M / b) ^ 2)| ≤ 512 * π * (M / b) ^ 3 ∧
        |(arccos U - (∫ x, straightDensity (schwIndexRadialDeriv M) b x)) -
          2 * π * (M / b) ^ 2| ≤ 592 * π * (M / b) ^ 3 := by
  let H := schw_model hM hb hw
  refine ⟨H.outer.incident_ivp H.normalized, fun P => ?_⟩
  let Q := P.toRay H.outer H.normalized
  obtain ⟨X, Y, U, V, hi, ho, hd⟩ := schwarzschild_observed hM hb hw Q
  have hx : X = 1 := tendsto_nhds_unique hi.2.1 P.forward
  have hy : Y = 0 := tendsto_nhds_unique hi.2.2.1 P.transverse
  simp only [hx, hy, one_mul, zero_mul, add_zero] at hd
  have he := Q.scattering_formula
  rw [Q.rate_curvature] at he
  exact ⟨P.impact H.normalized, Q.unit, H.outer.radius 0, U, V,
    H.outer.radius_gt 0, H.outer.turn_eq, ho.2.1, ho.2.2.1, ho.2.2.2.2,
    he.1, he.2.1, hd.1, hd.2.1, hd.1.trans he.2.2, hd.2.2⟩

end SeedCore.V5.B5Bend
