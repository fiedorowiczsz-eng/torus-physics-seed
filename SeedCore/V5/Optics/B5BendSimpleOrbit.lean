import SeedCore.V5.Optics.B5BendSimpleRay

/-!
# All two-ended orbits at a simple outermost root

No global monotonicity of the optical radius or symmetry of the given
path is required. The signed coordinate is recovered from the conserved
projections and the orbit agrees radially with the explicit construction
up to a translation in arclength.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend.FermatArc

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

variable {n dn : ℝ → ℝ} {b : ℝ} (P : FermatArc n dn b)

theorem r_cont : Continuous P.r :=
  continuous_iff_continuousAt.mpr fun t => (P.r_deriv t).continuousAt

theorem optical_bound (s : ℝ) : b ^ 2 ≤ opticalRadius n (P.r s) ^ 2 := by
  rw [← sub_nonneg, ← P.radial_identity]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

def q (s : ℝ) : ℝ :=
  (P.x s * (n (P.r s) * P.vx s) + P.y s * (n (P.r s) * P.vy s)) / b

theorem q_deriv (s : ℝ) : HasDerivAt P.q (slope n dn (P.r s) / b) s := by
  obtain ⟨hp, _, hx, hy, hpx, hpy⟩ := P.law s
  have hr : 0 < P.r s := hp
  have hs : P.r s ^ 2 = P.x s ^ 2 + P.y s ^ 2 := Real.sq_sqrt (by positivity)
  refine (((hx.mul hpx).add (hy.mul hpy)).div_const b).congr_deriv ?_
  apply congrArg (· / b)
  change P.vx s * (n (P.r s) * P.vx s) + P.x s * (dn (P.r s) / P.r s * P.x s) +
    (P.vy s * (n (P.r s) * P.vy s) + P.y s * (dn (P.r s) / P.r s * P.y s)) =
      n (P.r s) + P.r s * dn (P.r s)
  field_simp
  linear_combination P.r s * n (P.r s) * P.unit s - dn (P.r s) * hs

theorem q_eq (hb : 0 < b) (s : ℝ) :
    b * P.q s = P.speed s * opticalRadius n (P.r s) := by
  have hr : 0 < P.r s := (P.law s).1
  rw [q, mul_div_cancel₀ _ hb.ne', speed, opticalRadius]
  field_simp

theorem q_square (hb : 0 < b) (s : ℝ) :
    (b * P.q s) ^ 2 = opticalRadius n (P.r s) ^ 2 - b ^ 2 := by
  rw [P.q_eq hb, mul_pow, P.radial_identity]

variable (F : SimpleTurn n dn b)

def signed (s : ℝ) : ℝ := b * P.q s / F.factor (P.r s)

variable {s₀ : ℝ} (h₀ : F.a ≤ P.r s₀)

include h₀

theorem outside_turn (s : ℝ) : F.a ≤ P.r s := by
  by_contra! h
  have hd := F.opt_deriv le_rfl
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  rw [slope_fun_def_field] at hs
  have hp : ∀ᶠ u in 𝓝[<] F.a, 0 < opticalRadius n u :=
    (hd.continuousAt.eventually (eventually_gt_nhds (F.opt_pos le_rfl))).filter_mono nhdsWithin_le_nhds
  have hr : ∀ᶠ u in 𝓝[<] F.a, P.r s < u :=
    (eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ u in 𝓝[<] F.a, u < F.a := self_mem_nhdsWithin
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := (hr.and (hu.and (hp.and
    (hs.eventually (eventually_gt_nhds F.simple))))).exists
  have hh : opticalRadius n u < b := by
    have h' := (lt_div_iff_of_neg (sub_neg.mpr h₂)).mp h₄
    rw [F.contact] at h'
    linarith
  obtain ⟨t, ht⟩ := intermediate_value_univ s s₀ P.r_cont
    (show u ∈ Icc (P.r s) (P.r s₀) from ⟨h₁.le, h₂.le.trans h₀⟩)
  have hv := P.optical_bound t
  rw [ht] at hv
  exact (pow_lt_pow_left₀ hh h₃.le (by decide : 2 ≠ 0)).not_ge hv

theorem signed_sq (s : ℝ) : P.signed F s ^ 2 = P.r s - F.a := by
  have hr := P.outside_turn F h₀ s
  rw [signed, div_pow, P.q_square F.hb, ← F.factor_identity hr,
    mul_div_cancel_right₀ _ (sq_pos_of_pos (F.factor_pos hr)).ne']

theorem signed_radius (s : ℝ) : F.R (P.signed F s) = P.r s := by
  rw [SimpleTurn.R, P.signed_sq F h₀]
  ring

theorem signed_deriv (s : ℝ) :
    HasDerivAt (P.signed F) (F.factor (P.r s) / (2 * opticalRadius n (P.r s))) s := by
  have hr := P.outside_turn F h₀ s
  have hp := F.factor_pos hr
  have ho := F.opt_pos hr
  rcases hr.eq_or_lt with h | h
  · have hz : b * P.q s = 0 := by
      apply sq_eq_zero_iff.mp
      rw [P.q_square F.hb, ← h, F.contact, sub_self]
    have hc : ContinuousAt (fun t => (F.factor (P.r t))⁻¹) s :=
      ((F.factor_cont hr).comp (P.r_deriv s).continuousAt).inv₀ hp.ne'
    have hh := vanishing_product ((P.q_deriv s).const_mul b) hz hc
    have he : P.signed F = fun t => b * P.q t * (F.factor (P.r t))⁻¹ := by
      funext t
      rw [signed, div_eq_mul_inv]
    rw [he]
    refine hh.congr_deriv ?_
    have hf : F.factor (P.r s) ^ 2 = 2 * opticalRadius n (P.r s) * slope n dn (P.r s) := by
      rw [← h, F.factor_at, F.contact, Real.sq_sqrt (mul_pos (mul_pos two_pos F.hb) F.simple).le]
    field_simp [F.hb.ne']
    linarith
  · have hw : P.signed F s ≠ 0 := by
      have hh := P.signed_sq F h₀ s
      intro hz
      rw [hz] at hh
      nlinarith
    have hg : DifferentiableAt ℝ (fun t => F.factor (P.r t)) s :=
      (F.factor_diff h).comp s (P.r_deriv s).differentiableAt
    have hd : DifferentiableAt ℝ (P.signed F) s :=
      ((P.q_deriv s).differentiableAt.const_mul b).div hg hp.ne'
    have he := hd.hasDerivAt.pow 2
    rw [show (P.signed F ^ 2) = fun t => P.r t - F.a from funext (P.signed_sq F h₀)] at he
    have hh := he.unique ((P.r_deriv s).sub_const F.a)
    norm_num at hh
    refine hd.hasDerivAt.congr_deriv ?_
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hw)
    rw [hh]
    have hs : P.signed F s * F.factor (P.r s) = P.speed s * opticalRadius n (P.r s) := by
      rw [signed, div_mul_cancel₀ _ hp.ne', P.q_eq F.hb]
    field_simp
    linarith

theorem clock_offset (s : ℝ) :
    F.clock (P.signed F s) = s + F.clock (P.signed F 0) := by
  let f := fun t => F.clock (P.signed F t) - t
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have h := P.outside_turn F h₀ t
    refine (((F.clock_deriv _).comp t (P.signed_deriv F h₀ t)).sub (hasDerivAt_id t)).congr_deriv ?_
    rw [SimpleTurn.speed, P.signed_radius F h₀]
    field_simp [(F.opt_pos h).ne', (F.factor_pos h).ne']
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  unfold f at h
  linarith

theorem radial_translation (s : ℝ) : P.r s = F.r (s + F.clock (P.signed F 0)) := by
  rw [SimpleTurn.r, ← P.clock_offset F h₀ s, F.coord_clock, P.signed_radius F h₀]

theorem escapes : Tendsto P.r atBot atTop ∧ Tendsto P.r atTop atTop := by
  let T := F.clock (P.signed F 0)
  rw [funext (P.radial_translation F h₀)]
  exact ⟨F.r_bot.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := T))),
    F.r_top.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := T)))⟩

omit h₀ in
def toEscape {wall : ℝ} (hw : wall < F.a) {t : ℝ} (ht : F.a ≤ P.r t) : Escape n dn wall b where
  x := P.x
  y := P.y
  vx := P.vx
  vy := P.vy
  law := P.law
  exterior := fun s => hw.trans_le (P.outside_turn F ht s)
  unit := P.unit
  impact := P.impact
  incoming := (P.escapes F ht).1
  outgoing := (P.escapes F ht).2

end SeedCore.V5.B5Bend.FermatArc

namespace SeedCore.V5.B5Bend.Escape

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

variable {n dn : ℝ → ℝ} {wall b : ℝ} (P : Escape n dn wall b)

theorem r_cont : Continuous P.r :=
  continuous_iff_continuousAt.mpr fun t => (P.r_deriv t).continuousAt

theorem reaches_above {r s : ℝ} (hr : P.r s ≤ r) : ∃ t, P.r t = r := by
  have ht : Tendsto P.r atTop atTop := P.outgoing
  obtain ⟨T, hT⟩ := (ht.eventually (eventually_ge_atTop r)).exists
  exact intermediate_value_univ s T P.r_cont (show r ∈ Icc (P.r s) (P.r T) from ⟨hr, hT⟩)

theorem optical_bound (s : ℝ) : b ^ 2 ≤ opticalRadius n (P.r s) ^ 2 :=
  P.arc.optical_bound s

def q : ℝ → ℝ := P.arc.q

theorem q_deriv (s : ℝ) : HasDerivAt P.q (slope n dn (P.r s) / b) s := P.arc.q_deriv s

theorem q_eq (hb : 0 < b) (s : ℝ) : b * P.q s = P.speed s * opticalRadius n (P.r s) :=
  P.arc.q_eq hb s

theorem q_square (hb : 0 < b) (s : ℝ) :
    (b * P.q s) ^ 2 = opticalRadius n (P.r s) ^ 2 - b ^ 2 := P.arc.q_square hb s

def rate (s : ℝ) : ℝ := P.vy s * deriv P.vx s - P.vx s * deriv P.vy s

theorem rate_eq {s : ℝ} (hd : HasDerivAt n (dn (P.r s)) (P.r s)) :
    P.rate s = -b * dn (P.r s) / (n (P.r s) ^ 2 * P.r s) := by
  have hn := hd.comp s (P.r_deriv s)
  obtain ⟨_, _, _, _, hpx, hpy⟩ := P.law s
  have hp (t : ℝ) : n (P.r t) ≠ 0 := (P.law t).2.1
  have aux (v : ℝ → ℝ) (hv : DifferentiableAt ℝ (fun t => n (P.r t) * v t) s) :
      DifferentiableAt ℝ v s := by
    have hh := hv.div hn.differentiableAt (hp s)
    have he : (fun t => n (P.r t) * v t) / (n ∘ P.r) = v := by
      funext t
      exact mul_div_cancel_left₀ _ (hp t)
    rwa [he] at hh
  have hx := (aux P.vx hpx.differentiableAt).hasDerivAt
  have hy := (aux P.vy hpy.differentiableAt).hasDerivAt
  have h := fermat_ray_exact_curvature P.law hn hx hy
  change P.vx s * deriv P.vy s - P.vy s * deriv P.vx s =
    -(dn (P.r s) / (n (P.r s) ^ 2 * P.r s)) * opticalAngularMomentum n P.x P.y P.vx P.vy s at h
  rw [fermat_bouguer_conserved P.law s 0, P.impact] at h
  unfold rate
  linear_combination -h

variable (F : SimpleTurn n dn b)

theorem outside_turn (s : ℝ) : F.a ≤ P.r s := by
  have ht : Tendsto P.r atTop atTop := P.outgoing
  obtain ⟨T, hT⟩ := (ht.eventually (eventually_ge_atTop F.a)).exists
  exact P.arc.outside_turn F (show F.a ≤ P.arc.r T from hT) s

def signed : ℝ → ℝ := P.arc.signed F

theorem radial_translation (s : ℝ) : P.r s = F.r (s + F.clock (P.signed F 0)) :=
  P.arc.radial_translation F (show F.a ≤ P.arc.r 0 from P.outside_turn F 0) s

theorem rate_translation (s : ℝ) : P.rate s = F.rate (s + F.clock (P.signed F 0)) := by
  rw [P.rate_eq (F.smooth _ (P.outside_turn F s)), P.radial_translation F s, F.rate_eq]

theorem rate_cont (F : SimpleTurn n dn b) : Continuous P.rate := by
  rw [funext (P.rate_translation F)]
  exact F.rate_cont.comp (continuous_id.add continuous_const)

/-- The signed angular integral has an improper limit for every two-ended
orbit, even if the optical derivative oscillates at infinity. -/
theorem scattering_limit {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l atBot) (hv : Tendsto v l atTop) :
    Tendsto (fun i => ∫ s in u i..v i, P.rate s) l
      (𝓝 (2 * (∫ t in Ioi F.a, polarDensity n b t) - π)) := by
  let T := F.clock (P.signed F 0)
  rw [funext (P.rate_translation F)]
  simp_rw [intervalIntegral.integral_comp_add_right]
  exact F.scattering_limit (hu.atBot_add (tendsto_const_nhds (x := T)))
    (hv.atTop_add (tendsto_const_nhds (x := T)))

/-- For an attractive exterior index the improper rotation integral is
absolutely convergent. -/
theorem scattering_integral (hg : ∀ r, F.a ≤ r → dn r ≤ 0) :
    Integrable P.rate ∧ (∫ s, P.rate s) = 2 * (∫ r in Ioi F.a, polarDensity n b r) - π := by
  have hn (s : ℝ) : ‖P.rate s‖ = P.rate s := by
    have h := P.outside_turn F s
    rw [Real.norm_eq_abs]
    apply abs_of_nonneg
    rw [P.rate_eq (F.smooth _ h)]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr F.hb.le) (hg _ h))
      (mul_nonneg (sq_nonneg _) (F.ha.le.trans h))
  have hl := P.scattering_limit F tendsto_neg_atTop_atBot tendsto_id
  have hi : Integrable P.rate := by
    refine integrable_of_intervalIntegral_norm_tendsto
      (2 * (∫ r in Ioi F.a, polarDensity n b r) - π)
      (fun _ => (P.rate_cont F).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    simp_rw [hn]
    exact hl
  exact ⟨hi, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) hl⟩

end SeedCore.V5.B5Bend.Escape
