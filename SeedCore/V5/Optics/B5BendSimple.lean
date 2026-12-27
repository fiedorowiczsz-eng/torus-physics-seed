import SeedCore.V5.Optics.B5BendExistence
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A simple outermost turning point without global optical monotonicity

The regular coordinate w is signed square-root distance from the turn.
It need not be the longitudinal momentum q. In particular (r n)' may
change sign arbitrarily far outside the turn. No derivative estimate at
infinity is used to establish convergence of the polar quadrature.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology

structure SimpleTurn (n dn : ℝ → ℝ) (b : ℝ) where
  a : ℝ
  ha : 0 < a
  hb : 0 < b
  smooth : ∀ r, a ≤ r → HasDerivAt n (dn r) r
  cont : ContinuousOn dn (Ici a)
  contact : opticalRadius n a = b
  simple : 0 < slope n dn a
  beyond : ∀ r, a < r → b < opticalRadius n r
  normalized : Tendsto n atTop (𝓝 1)

def Outer.toSimpleTurn {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)
    (hn : Tendsto n atTop (𝓝 1)) : SimpleTurn n dn b where
  a := E.radius 0
  ha := E.radius_pos 0
  hb := E.hb
  smooth := fun _ h => E.deriv _ ((E.radius_gt 0).le.trans h)
  cont := E.cont.mono (Ici_subset_Ici.mpr (E.radius_gt 0).le)
  contact := E.turn_eq
  simple := E.slope_pos (E.radius_gt 0).le
  beyond := fun _ h => E.turn_eq.symm.trans_lt
    (E.opt_strict (E.radius_gt 0).le ((E.radius_gt 0).trans h).le h)
  normalized := hn

namespace SimpleTurn

variable {n dn : ℝ → ℝ} {b : ℝ} (F : SimpleTurn n dn b)

theorem opt_ge {r : ℝ} (hr : F.a ≤ r) : b ≤ opticalRadius n r := by
  rcases hr.eq_or_lt with rfl | h
  · exact F.contact.ge
  · exact (F.beyond r h).le

theorem opt_pos {r : ℝ} (hr : F.a ≤ r) : 0 < opticalRadius n r :=
  F.hb.trans_le (F.opt_ge hr)

theorem index_pos {r : ℝ} (hr : F.a ≤ r) : 0 < n r :=
  pos_of_mul_pos_right (F.opt_pos hr) (F.ha.le.trans hr)

theorem opt_deriv {r : ℝ} (hr : F.a ≤ r) :
    HasDerivAt (opticalRadius n) (slope n dn r) r := by
  refine ((hasDerivAt_id r).mul (F.smooth _ hr)).congr_deriv ?_
  simp only [one_mul, id_eq, slope]

theorem square_deriv {r : ℝ} (hr : F.a ≤ r) :
    HasDerivAt (fun t => opticalRadius n t ^ 2) (2 * opticalRadius n r * slope n dn r) r := by
  refine ((F.opt_deriv hr).pow 2).congr_deriv ?_
  norm_num

def factor (r : ℝ) : ℝ := √(dslope (fun t => opticalRadius n t ^ 2) F.a r)

theorem factor_at : F.factor F.a = √(2 * b * slope n dn F.a) := by
  rw [factor, dslope_same, (F.square_deriv le_rfl).deriv, F.contact]

theorem factor_alt {r : ℝ} (hr : F.a < r) :
    F.factor r = √((opticalRadius n r ^ 2 - b ^ 2) / (r - F.a)) := by
  rw [factor, dslope_of_ne _ hr.ne', slope_def_field, F.contact]

theorem radical_pos {r : ℝ} (hr : F.a < r) : 0 < opticalRadius n r ^ 2 - b ^ 2 :=
  sub_pos.mpr (pow_lt_pow_left₀ (F.beyond r hr) F.hb.le (by decide : 2 ≠ 0))

theorem factor_pos {r : ℝ} (hr : F.a ≤ r) : 0 < F.factor r := by
  rcases hr.eq_or_lt with rfl | h
  · rw [F.factor_at]
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos F.hb) F.simple)
  · rw [F.factor_alt h]
    exact Real.sqrt_pos.mpr (div_pos (F.radical_pos h) (sub_pos.mpr h))

theorem factor_cont {r : ℝ} (hr : F.a ≤ r) : ContinuousAt F.factor r := by
  unfold factor
  exact ContinuousAt.sqrt (by
    rcases hr.eq_or_lt with rfl | h
    · exact continuousAt_dslope_same.mpr (F.square_deriv le_rfl).differentiableAt
    · exact (continuousAt_dslope_of_ne h.ne').mpr (F.square_deriv h.le).continuousAt)

theorem factor_diff {r : ℝ} (hr : F.a < r) : DifferentiableAt ℝ F.factor r := by
  have hp : 0 < dslope (fun t => opticalRadius n t ^ 2) F.a r :=
    Real.sqrt_pos.mp (F.factor_pos hr.le)
  exact ((differentiableAt_dslope_of_ne hr.ne').mpr
    (F.square_deriv hr.le).differentiableAt).sqrt hp.ne'

theorem factor_identity {r : ℝ} (hr : F.a ≤ r) :
    (r - F.a) * F.factor r ^ 2 = opticalRadius n r ^ 2 - b ^ 2 := by
  have hp : 0 < dslope (fun t => opticalRadius n t ^ 2) F.a r :=
    Real.sqrt_pos.mp (F.factor_pos hr)
  have he := sub_smul_dslope (fun t => opticalRadius n t ^ 2) F.a r
  rw [smul_eq_mul, F.contact] at he
  rw [factor, Real.sq_sqrt hp.le]
  exact he

theorem factor_top : Tendsto F.factor atTop atTop := by
  have h : Tendsto (fun r : ℝ => r / 8) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  apply Real.tendsto_sqrt_atTop.comp
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_gt_atTop F.a, eventually_ge_atTop (4 * b),
    F.normalized.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with r hr h₁ h₂
  have hp := F.ha.trans hr
  rw [dslope_of_ne _ hr.ne', slope_def_field, F.contact, le_div_iff₀ (sub_pos.mpr hr)]
  have he : r / 2 ≤ opticalRadius n r := by
    unfold opticalRadius
    linarith [mul_le_mul_of_nonneg_left h₂.le hp.le]
  nlinarith [F.hb, F.ha, sq_nonneg r, mul_pos hp F.ha]

def R (w : ℝ) : ℝ := F.a + w ^ 2

theorem R_deriv (w : ℝ) : HasDerivAt F.R (2 * w) w := by
  refine ((hasDerivAt_pow 2 w).const_add F.a).congr_deriv ?_
  norm_num

@[simp] theorem R_zero : F.R 0 = F.a := by simp [R]
@[simp] theorem R_neg (w : ℝ) : F.R (-w) = F.R w := by simp [R]

theorem R_ge (w : ℝ) : F.a ≤ F.R w := le_add_of_nonneg_right (sq_nonneg _)

theorem R_pos (w : ℝ) : 0 < F.R w := F.ha.trans_le (F.R_ge w)

theorem R_gt {w : ℝ} (hw : w ≠ 0) : F.a < F.R w :=
  lt_add_of_pos_right _ (sq_pos_of_ne_zero hw)

theorem R_top : Tendsto F.R atTop atTop :=
  tendsto_atTop_mono (fun w => le_add_of_nonneg_left F.ha.le)
    (tendsto_pow_atTop (by decide : 2 ≠ 0))

theorem R_bot : Tendsto F.R atBot atTop := by
  simpa only [Function.comp_def, F.R_neg] using F.R_top.comp tendsto_neg_atBot_atTop

theorem R_cocompact : Tendsto F.R (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop]
  exact F.R_bot.sup F.R_top

theorem R_cont : Continuous F.R := continuous_iff_continuousAt.mpr fun w => (F.R_deriv w).continuousAt

theorem factor_R_cont : Continuous (fun w => F.factor (F.R w)) :=
  continuous_iff_continuousAt.mpr fun w =>
    (F.factor_cont (F.R_ge w)).comp (F.R_deriv w).continuousAt

theorem opt_R_cont : Continuous (fun w => opticalRadius n (F.R w)) :=
  continuous_iff_continuousAt.mpr fun w =>
    (F.opt_deriv (F.R_ge w)).continuousAt.comp (F.R_deriv w).continuousAt

theorem identity (w : ℝ) :
    (w * F.factor (F.R w)) ^ 2 = opticalRadius n (F.R w) ^ 2 - b ^ 2 := by
  rw [mul_pow, ← F.factor_identity (F.R_ge w), show F.R w - F.a = w ^ 2 by simp [R]]

def polar (w : ℝ) : ℝ := 2 * b / (F.R w * F.factor (F.R w))
def speed (w : ℝ) : ℝ := 2 * opticalRadius n (F.R w) / F.factor (F.R w)

theorem polar_pos (w : ℝ) : 0 < F.polar w :=
  div_pos (mul_pos two_pos F.hb) (mul_pos (F.R_pos w) (F.factor_pos (F.R_ge w)))

theorem speed_pos (w : ℝ) : 0 < F.speed w :=
  div_pos (mul_pos two_pos (F.opt_pos (F.R_ge w))) (F.factor_pos (F.R_ge w))

theorem polar_cont : Continuous F.polar :=
  continuous_const.div (F.R_cont.mul F.factor_R_cont)
    (fun w => (mul_pos (F.R_pos w) (F.factor_pos (F.R_ge w))).ne')

theorem speed_cont : Continuous F.speed :=
  (F.opt_R_cont.const_mul _).div F.factor_R_cont (fun w => (F.factor_pos (F.R_ge w)).ne')

@[simp] theorem polar_neg (w : ℝ) : F.polar (-w) = F.polar w := by simp [polar]
@[simp] theorem speed_neg (w : ℝ) : F.speed (-w) = F.speed w := by simp [speed]

theorem speed_growth (w : ℝ) : |w| ≤ F.speed w := by
  have h₁ := F.factor_pos (F.R_ge w)
  have h₂ := F.opt_pos (F.R_ge w)
  rw [speed, le_div_iff₀ h₁]
  have h : (|w| * F.factor (F.R w)) ^ 2 ≤ opticalRadius n (F.R w) ^ 2 := by
    rw [mul_pow, sq_abs, ← mul_pow, F.identity]
    exact sub_le_self _ (sq_nonneg _)
  nlinarith

theorem speed_cocompact : Tendsto F.speed (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop]
  apply Tendsto.sup
  · exact tendsto_atTop_mono (fun w => (neg_le_abs w).trans (F.speed_growth w)) tendsto_neg_atBot_atTop
  · exact tendsto_atTop_mono (fun w => (le_abs_self w).trans (F.speed_growth w)) tendsto_id

theorem polar_integrable : Integrable F.polar := by
  obtain ⟨z, hz⟩ := F.factor_R_cont.exists_forall_le (F.factor_top.comp F.R_cocompact)
  have ha := F.ha
  have hb := F.hb
  have h₀ := F.factor_pos (F.R_ge z)
  let C := 2 * b * (1 + F.a) / (F.a * F.factor (F.R z))
  refine (weight_int.const_mul C).mono' F.polar_cont.aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (F.polar_pos w)]
  have hw := F.factor_pos (F.R_ge w)
  have hr := F.R_pos w
  have hl : F.a * (1 + w ^ 2) ≤ (1 + F.a) * F.R w := by
    unfold R
    nlinarith [sq_nonneg w, sq_nonneg F.a]
  have he := mul_le_mul hl (hz w) h₀.le (by positivity)
  change 2 * b / (F.R w * F.factor (F.R w)) ≤
    2 * b * (1 + F.a) / (F.a * F.factor (F.R z)) * (1 + w ^ 2)⁻¹
  field_simp
  linarith

theorem radial_change {w : ℝ} (hw : 0 < w) :
    (2 * w) • polarDensity n b (F.R w) = F.polar w := by
  have hh := F.factor_pos (F.R_ge w)
  have hp := F.R_pos w
  rw [smul_eq_mul, polarDensity, ← F.identity, Real.sqrt_sq (mul_pos hw hh).le, polar]
  field_simp

theorem radial_image : F.R '' Ioi 0 = Ioi F.a := by
  ext r
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact F.R_gt (ne_of_gt hw)
  · intro hr
    have h := sub_pos.mpr (show F.a < r from hr)
    refine ⟨√(r - F.a), Real.sqrt_pos.mpr h, ?_⟩
    rw [R, Real.sq_sqrt h.le]
    ring

theorem radial_mono : MonotoneOn F.R (Ioi 0) := by
  intro u hu v _ h
  exact add_le_add_right (pow_le_pow_left₀ (le_of_lt hu) h 2) F.a

theorem radial_integrable : IntegrableOn (polarDensity n b) (Ioi F.a) := by
  rw [← F.radial_image, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioi (fun w _ => (F.R_deriv w).hasDerivWithinAt) F.radial_mono]
  exact F.polar_integrable.integrableOn.congr_fun
    (fun _ hw => (F.radial_change hw).symm) measurableSet_Ioi

theorem radial_half : (∫ r in Ioi F.a, polarDensity n b r) = ∫ w in Ioi 0, F.polar w := by
  rw [← F.radial_image, integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi (fun w _ => (F.R_deriv w).hasDerivWithinAt) F.radial_mono]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ hw => F.radial_change hw)

def clock (w : ℝ) : ℝ := ∫ u in (0 : ℝ)..w, F.speed u

theorem clock_deriv (w : ℝ) : HasDerivAt F.clock (F.speed w) w := primitive_deriv F.speed_cont w

theorem clock_ranges : StrictMono F.clock ∧ Tendsto F.clock atBot atBot ∧
    Tendsto F.clock atTop atTop ∧ Function.Surjective F.clock := by
  obtain ⟨w, hw⟩ := F.speed_cont.exists_forall_le F.speed_cocompact
  exact increasing_onto (F.speed_pos w) F.clock_deriv hw

def coord : ℝ → ℝ := Function.invFun F.clock

theorem clock_coord (s : ℝ) : F.clock (F.coord s) = s :=
  Function.rightInverse_invFun F.clock_ranges.2.2.2 s

theorem coord_clock (w : ℝ) : F.coord (F.clock w) = w :=
  Function.leftInverse_invFun F.clock_ranges.1.injective w

@[simp] theorem coord_zero : F.coord 0 = 0 := by
  simpa only [clock, intervalIntegral.integral_same] using F.coord_clock 0

theorem coord_cont : Continuous F.coord := by
  have hm : Monotone F.coord := fun s t h =>
    F.clock_ranges.1.le_iff_le.mp (by rw [F.clock_coord, F.clock_coord]; exact h)
  exact hm.continuous_of_surjective (Function.invFun_surjective F.clock_ranges.1.injective)

theorem coord_bot : Tendsto F.coord atBot atBot := by
  apply tendsto_atBot.2
  intro T
  filter_upwards [eventually_le_atBot (F.clock T)] with s hs
  exact F.clock_ranges.1.le_iff_le.mp (by rw [F.clock_coord]; exact hs)

theorem coord_top : Tendsto F.coord atTop atTop := by
  apply tendsto_atTop.2
  intro T
  filter_upwards [eventually_ge_atTop (F.clock T)] with s hs
  exact F.clock_ranges.1.le_iff_le.mp (by rw [F.clock_coord]; exact hs)

theorem coord_deriv (s : ℝ) :
    HasDerivAt F.coord (F.factor (F.R (F.coord s)) / (2 * opticalRadius n (F.R (F.coord s)))) s := by
  refine HasDerivAt.congr_deriv
    (HasDerivAt.of_local_left_inverse F.coord_cont.continuousAt (F.clock_deriv (F.coord s))
      (F.speed_pos _).ne' (Eventually.of_forall F.clock_coord)) ?_
  rw [speed, inv_div]

end SimpleTurn
end SeedCore.V5.B5Bend

namespace SeedCore.V5.B5Bend.SimpleTurn

open Set Real Filter MeasureTheory Topology

variable {n dn : ℝ → ℝ} {b : ℝ} (F : SimpleTurn n dn b)

theorem singular_coefficient :
    0 < b / (F.a * √(2 * b * slope n dn F.a)) ∧
    Tendsto (fun r => √(r - F.a) * polarDensity n b r)
      (𝓝[>] F.a) (𝓝 (b / (F.a * √(2 * b * slope n dn F.a)))) := by
  have hh := F.factor_pos le_rfl
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] F.a) (𝓝 F.a) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [← F.factor_at]
  refine ⟨div_pos F.hb (mul_pos F.ha hh), ?_⟩
  have h := (tendsto_const_nhds (x := b)).div (ht.mul ((F.factor_cont le_rfl).tendsto.comp ht))
    (mul_pos F.ha hh).ne'
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : F.a < r := hr
  have h₁ := F.radical_pos hr'
  have h₂ := sub_pos.mpr hr'
  have hr₀ := F.ha.trans hr'
  change b / (r * F.factor r) = _
  rw [F.factor_alt hr', polarDensity, Real.sqrt_div h₁.le]
  field_simp

private theorem two_limits :
    Tendsto (fun t : ℝ × ℝ => ∫ r in t.1..t.2, polarDensity n b r)
      ((𝓝[>] F.a) ×ˢ atTop) (𝓝 (∫ r in Ioi F.a, polarDensity n b r)) := by
  let l : Filter (ℝ × ℝ) := (𝓝[>] F.a) ×ˢ atTop
  have ha : Tendsto Prod.fst l (𝓝[>] F.a) := tendsto_fst
  have hz : Tendsto Prod.snd l atTop := tendsto_snd
  have ha' := tendsto_nhds_of_tendsto_nhdsWithin ha
  have hc : AECover (volume.restrict (Ioi F.a)) l (fun i => Ioc i.1 i.2) :=
    (aecover_Ioi_of_Ioi ha').inter (aecover_Iic hz)
  have ht := hc.integral_tendsto_of_countably_generated F.radial_integrable
  refine ht.congr' ?_
  filter_upwards [ha.eventually self_mem_nhdsWithin, ha'.eventually
    (eventually_lt_nhds (show F.a < F.a + 1 by linarith)),
    hz.eventually (eventually_ge_atTop (F.a + 1))] with i hi h₁ h₂
  rw [intervalIntegral.integral_of_le (h₁.le.trans h₂),
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc i.1 i.2 ⊆ Ioi F.a from fun _ h => lt_trans hi h.1)]

private theorem pair_comp {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    {a t : ℝ} (g : ℝ → ℝ → ℝ)
    (hg : Tendsto (fun z : ℝ × ℝ => g z.1 z.2) ((𝓝[>] a) ×ˢ atTop) (𝓝 t))
    (hu : Tendsto u l (𝓝[>] a)) (hv : Tendsto v l atTop) :
    Tendsto (fun i => g (u i) (v i)) l (𝓝 t) :=
  hg.comp (hu.prodMk hv)

/-- Independent removal of the turning-point and far-field cutoffs. -/
theorem improper_limit {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l (𝓝[>] F.a)) (hv : Tendsto v l atTop) :
    Tendsto (fun i => ∫ r in u i..v i, polarDensity n b r) l
      (𝓝 (∫ r in Ioi F.a, polarDensity n b r)) :=
  pair_comp (fun a z => ∫ r in a..z, polarDensity n b r) F.two_limits hu hv

end SeedCore.V5.B5Bend.SimpleTurn
