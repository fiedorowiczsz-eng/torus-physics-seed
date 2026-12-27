import SeedCore.V5.Optics.B5RayEuler

/-!
Admissible variations and actual constrained local minima. Closeness in
position and velocity is uniform on the segment. These results also show
that small variations stay in the positive, regular class, so that the
optical times differentiated in the variational theorem are genuine
integrals of continuous positive functions.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : E → ℝ} {a b δ : ℝ} {γ η : ℝ → E}

theorem RegularSegment.timeDensity_continuous (h : RegularSegment n γ a b) :
    ContinuousOn (fun t => n (γ t) * ‖deriv γ t‖) (Icc a b) :=
  fun t ht => (((h.index t ht).continuousAt.comp (h.diff t ht).continuousAt).mul
    (h.velocity t ht).norm).continuousWithinAt

theorem RegularSegment.integrable (h : RegularSegment n γ a b) :
    IntervalIntegrable (fun t => n (γ t) * ‖deriv γ t‖) volume a b :=
  h.timeDensity_continuous.intervalIntegrable_of_Icc h.lt.le

theorem RegularSegment.time_pos (h : RegularSegment n γ a b) :
    0 < opticalTime n γ a b := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) : 0 < n (γ t) * ‖deriv γ t‖ :=
    mul_pos (h.positive t ht) (norm_pos_iff.mpr (h.regular t ht))
  exact intervalIntegral.integral_pos h.lt h.timeDensity_continuous
    (fun t ht => (hp t (Ioc_subset_Icc_self ht)).le)
    ⟨a, left_mem_Icc.mpr h.lt.le, hp a (left_mem_Icc.mpr h.lt.le)⟩

theorem RegularSegment.variation_regular (h : RegularSegment n γ a b) (hη : ContDiff ℝ 1 η) :
    ∀ᶠ e in 𝓝 (0 : ℝ), RegularSegment n (vary γ η e) a b := by
  obtain ⟨hηd, hηc⟩ := contDiff_one_iff_deriv.mp hη
  filter_upwards [h.variation_neighbourhood hη] with e he
  refine ⟨h.lt, ?_, ?_, ?_, fun t ht => (he t ht).1, fun t ht => (he t ht).2.1⟩
  · intro t ht
    exact ((h.diff t ht).hasDerivAt.add ((hηd t).hasDerivAt.const_smul e)).differentiableAt
  · intro t ht
    have hc : ContinuousAt (fun u => deriv γ u + e • deriv η u) t :=
      (h.velocity t ht).add (continuousAt_const.smul hηc.continuousAt)
    refine hc.congr ?_
    filter_upwards [(h.velocity t ht).eventually (eventually_ne_nhds (h.regular t ht))] with u hu
    exact (deriv_vary (differentiableAt_of_deriv_ne_zero hu) (hηd u) e).symm
  · intro t ht
    rw [deriv_vary (h.diff t ht) (hηd t)]
    exact (he t ht).2.2

theorem RegularSegment.variation_close (h : RegularSegment n γ a b) (hη : ContDiff ℝ 1 η)
    (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      dist (vary γ η e t) (γ t) < δ ∧ dist (deriv (vary γ η e) t) (deriv γ t) < δ := by
  have bound (z : ℝ → E) (hz : Continuous z) :
      ∀ᶠ e in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b, ‖e • z t‖ < δ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hc : ContinuousAt (fun p : ℝ × ℝ => ‖p.1 • z p.2‖) ((0 : ℝ), t) :=
      (continuousAt_fst.smul (hz.continuousAt.comp continuousAt_snd)).norm
    exact hc.eventually (gt_mem_nhds (by simpa only [zero_smul, norm_zero] using hδ))
  obtain ⟨hηd, hηc⟩ := contDiff_one_iff_deriv.mp hη
  filter_upwards [bound η hη.continuous, bound _ hηc] with e h₁ h₂
  intro t ht
  rw [deriv_vary (h.diff t ht) (hηd t)]
  simpa only [vary, dist_eq_norm, add_sub_cancel_left] using And.intro (h₁ t ht) (h₂ t ht)

/-- Local minimality among regular positive-index paths with the same
endpoints, in the uniform C¹ topology on the specified interval. -/
def LocalTimeMinimum (n : E → ℝ) (γ : ℝ → E) (a b : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ β : ℝ → E, RegularSegment n β a b → β a = γ a → β b = γ b →
    (∀ t ∈ Icc a b, dist (β t) (γ t) < δ ∧ dist (deriv β t) (deriv γ t) < δ) →
      opticalTime n γ a b ≤ opticalTime n β a b

variable [CompleteSpace E]

theorem stationary_of_localTimeMinimum (h : RegularSegment n γ a b)
    (hm : LocalTimeMinimum n γ a b) : Stationary n γ a b := by
  obtain ⟨δ, hδ, hmin⟩ := hm
  apply stationary_of_extremal h
  intro η hη
  left
  have hz : vary γ η 0 = γ := by funext t; simp [vary]
  change ∀ᶠ e in 𝓝 (0 : ℝ), opticalTime n (vary γ η 0) a b ≤ opticalTime n (vary γ η e) a b
  rw [hz]
  filter_upwards [h.variation_regular hη.1, h.variation_close hη.1 hδ] with e hr hc
  obtain ⟨ha, hb⟩ := vary_fixes_endpoints (γ := γ) hη e
  exact hmin _ hr ha hb hc

theorem localTimeMinimum_arc (h : RegularSegment n γ a b)
    (hm : LocalTimeMinimum n γ a b) (hu : ∀ t ∈ Icc a b, ‖deriv γ t‖ = 1) :
    ∀ t ∈ Ioo a b, HasDerivAt (fun u => n (γ u) • deriv γ u) (∇ n (γ t)) t :=
  (stationary_iff_arc h hu).mp (stationary_of_localTimeMinimum h hm)

end SeedCore.V5.B5Ray
