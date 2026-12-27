import SeedCore.V5.Optics.B5BendSimpleOrbit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Necessary and sufficient conditions for exterior scattering

A twice differentiable positive radial index tending to one has a
two-ended ray of impact b if and only if its optical radius has a
simple outermost contact with b. In particular no monotonicity on the
entire exterior is required. Degenerate contacts are excluded by a
differential inequality for the radial displacement and momentum pair.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology

structure Medium (n dn : ℝ → ℝ) (wall : ℝ) : Prop where
  hw : 0 ≤ wall
  positive : ∀ r, wall < r → 0 < n r
  smooth : ∀ r, wall < r → HasDerivAt n (dn r) r
  second : ∀ r, wall < r → DifferentiableAt ℝ dn r
  normalized : Tendsto n atTop (𝓝 1)

namespace Medium

variable {n dn : ℝ → ℝ} {wall b : ℝ} (H : Medium n dn wall)

include H

theorem opt_deriv {r : ℝ} (hr : wall < r) :
    HasDerivAt (opticalRadius n) (slope n dn r) r := by
  refine ((hasDerivAt_id r).mul (H.smooth _ hr)).congr_deriv ?_
  simp only [one_mul, id_eq, slope]

theorem slope_diff {r : ℝ} (hr : wall < r) : DifferentiableAt ℝ (slope n dn) r :=
  (H.smooth _ hr).differentiableAt.add (differentiableAt_id.mul (H.second _ hr))

theorem opt_pos {r : ℝ} (hr : wall < r) : 0 < opticalRadius n r :=
  mul_pos (H.hw.trans_lt hr) (H.positive r hr)

theorem opt_bound (P : Escape n dn wall b) (t : ℝ) : b ≤ opticalRadius n (P.r t) := by
  have hp := H.opt_pos (show wall < P.r t from P.exterior t)
  nlinarith [P.optical_bound t]

theorem speed_bound (P : Escape n dn wall b) (hb : 0 < b) (t : ℝ) :
    |P.speed t| ≤ |P.q t| := by
  apply le_of_mul_le_mul_left _ hb
  have he := congrArg abs (P.q_eq hb t)
  rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (hb.trans_le (H.opt_bound P t))] at he
  rw [he, mul_comm b]
  exact mul_le_mul_of_nonneg_left (H.opt_bound P t) (abs_nonneg _)

/-- A finite-time touch of a double root would force the trajectory to
remain there. The bound is obtained on a single compact time interval. -/
theorem no_degenerate (P : Escape n dn wall b) (hb : 0 < b) {s : ℝ}
    (hs : opticalRadius n (P.r s) = b) : slope n dn (P.r s) ≠ 0 := by
  intro hzero
  let a := P.r s
  have hz : P.q s = 0 := by
    have he := P.q_square hb s
    rw [hs, sub_self, sq_eq_zero_iff, mul_eq_zero] at he
    exact he.resolve_left hb.ne'
  have ht : Tendsto P.r atTop atTop := P.outgoing
  obtain ⟨T, hT, hfar⟩ := ((eventually_ge_atTop s).and
    (ht.eventually (eventually_gt_atTop a))).exists
  let G := fun t => dslope (slope n dn) a (P.r t)
  have hc : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h : ContinuousAt (dslope (slope n dn) a) (P.r t) := by
      by_cases he : P.r t = a
      · rw [he]
        exact continuousAt_dslope_same.mpr (H.slope_diff (P.exterior s))
      · exact (continuousAt_dslope_of_ne he).mpr (H.slope_diff (P.exterior t)).continuousAt
    exact h.comp P.r_cont.continuousAt
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := s) (b := T)).exists_bound_of_continuousOn hc.continuousOn
  let C := max 1 (K / b)
  let f := fun t => (P.r t - a, P.q t)
  let df := fun t => (P.speed t, slope n dn (P.r t) / b)
  have hd (t : ℝ) : HasDerivAt f (df t) t :=
    ((P.r_deriv t).sub_const a).prodMk (P.q_deriv t)
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h₀ : f s = 0 := by simp [f, a, hz]
  have hbound (t : ℝ) (ht' : t ∈ Ico s T) : ‖df t‖ ≤ C * ‖f t‖ := by
    have h₁ : 1 ≤ C := le_max_left _ _
    have hc' : 0 ≤ C := zero_le_one.trans h₁
    have hx : (P.r t - a) * G t = slope n dn (P.r t) := by
      have hh := sub_smul_dslope (slope n dn) a (P.r t)
      change slope n dn a = 0 at hzero
      rwa [smul_eq_mul, hzero, sub_zero] at hh
    have hg : |G t| ≤ K := by
      rw [← Real.norm_eq_abs]
      exact hK t (Ico_subset_Icc_self ht')
    simp only [df, f, Prod.norm_def, Real.norm_eq_abs]
    apply max_le
    · exact (H.speed_bound P hb t).trans
        ((le_max_right _ _).trans (le_mul_of_one_le_left
          ((abs_nonneg _).trans (le_max_right _ _)) h₁))
    · rw [abs_div, abs_of_pos hb, ← hx, abs_mul, mul_div_assoc, mul_comm]
      have h₂ : |G t| / b ≤ C :=
        (div_le_div_of_nonneg_right hg hb.le).trans (le_max_right _ _)
      exact mul_le_mul h₂ (le_max_left _ _) (abs_nonneg _) hc'
  have he := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) h₀ hbound T ⟨hT, le_rfl⟩
  have hh : P.r T - a = 0 := congrArg Prod.fst he
  exact (sub_pos.mpr hfar).ne' hh

theorem simple_of_escape (P : Escape n dn wall b) (hb : 0 < b) :
    ∃ a : ℝ, wall < a ∧ opticalRadius n a = b ∧ 0 < slope n dn a ∧
      ∀ r, a < r → b < opticalRadius n r := by
  obtain ⟨s, hs⟩ := P.reaches_barrier
  have hw : wall < P.r s := P.exterior s
  have he : opticalRadius n (P.r s) = b := by nlinarith [H.opt_pos hw]
  have hge (r : ℝ) (hr : P.r s ≤ r) : b ≤ opticalRadius n r := by
    obtain ⟨t, rfl⟩ := P.reaches_above hr
    exact H.opt_bound P t
  refine ⟨P.r s, hw, he, ?_, ?_⟩
  · have hh := (hasDerivAt_iff_tendsto_slope_left_right.mp (H.opt_deriv hw)).2
    rw [slope_fun_def_field, he] at hh
    have hpos : 0 ≤ slope n dn (P.r s) := by
      apply ge_of_tendsto hh
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h : P.r s < r := hr
      exact div_nonneg (sub_nonneg.mpr (hge r h.le)) (sub_nonneg.mpr h.le)
    exact hpos.lt_of_ne (H.no_degenerate P hb he).symm
  · intro r hr
    apply lt_of_le_of_ne (hge r hr.le)
    intro h
    obtain ⟨t, ht⟩ := P.reaches_above hr.le
    have hm : IsLocalMin (opticalRadius n) r := by
      filter_upwards [eventually_gt_nhds hr] with u hu
      exact h.ge.trans (hge u hu.le)
    have h₀ := hm.hasDerivAt_eq_zero (H.opt_deriv (hw.trans hr))
    rw [← ht] at h₀ h
    exact H.no_degenerate P hb h.symm h₀

theorem branch_of_escape (P : Escape n dn wall b) (hb : 0 < b) :
    ∃ F : SimpleTurn n dn b, wall < F.a := by
  obtain ⟨a, ha, he, hs, ho⟩ := H.simple_of_escape P hb
  exact ⟨⟨a, H.hw.trans_lt ha, hb, fun r hr => H.smooth r (ha.trans_le hr),
    fun r hr => (H.second r (ha.trans_le hr)).continuousAt.continuousWithinAt,
    he, hs, ho, H.normalized⟩, ha⟩

/-- A sharp criterion in terms of the index and its derivative alone. -/
theorem scattering_iff (hb : 0 < b) :
    Nonempty (Escape n dn wall b) ↔
      ∃ a : ℝ, wall < a ∧ opticalRadius n a = b ∧ 0 < slope n dn a ∧
        ∀ r, a < r → b < opticalRadius n r := by
  constructor
  · rintro ⟨P⟩
    exact H.simple_of_escape P hb
  · rintro ⟨a, ha, he, hs, ho⟩
    let F : SimpleTurn n dn b :=
      ⟨a, H.hw.trans_lt ha, hb, fun r hr => H.smooth r (ha.trans_le hr),
        fun r hr => (H.second r (ha.trans_le hr)).continuousAt.continuousWithinAt,
        he, hs, ho, H.normalized⟩
    exact ⟨F.solution ha⟩

theorem complete_formula (P : Escape n dn wall b) (hb : 0 < b) :
    ∃ a : ℝ, wall < a ∧ opticalRadius n a = b ∧ 0 < slope n dn a ∧
      (∀ r, a < r → b < opticalRadius n r) ∧
      IntegrableOn (polarDensity n b) (Ioi a) ∧
      ∀ {ι : Type} {l : Filter ι} {u v : ι → ℝ}, Tendsto u l atBot → Tendsto v l atTop →
        Tendsto (fun i => ∫ s in u i..v i, P.rate s) l
          (𝓝 (2 * (∫ r in Ioi a, polarDensity n b r) - π)) := by
  obtain ⟨F, hw⟩ := H.branch_of_escape P hb
  exact ⟨F.a, hw, F.contact, F.simple, F.beyond, F.radial_integrable,
    fun hu hv => P.scattering_limit F hu hv⟩

end Medium
end SeedCore.V5.B5Bend
