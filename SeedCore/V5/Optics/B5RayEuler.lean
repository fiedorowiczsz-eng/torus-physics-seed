import SeedCore.V5.Optics.B5RayVariation

/-!
The stationary condition for the optical-time functional is equivalent to the
Euler-Lagrange equation. The unit-speed condition is used only after taking
the first variation. At an interior point, all derivatives below are ordinary
two-sided derivatives.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ} {γ : ℝ → E} {n : E → ℝ}

/-- The weak equation is obtained by differentiating the integral. -/
theorem stationary_iff_weak (h : RegularSegment n γ a b) :
    Stationary n γ a b ↔ WeakEquation a b
      (fun t => force n (γ t) (deriv γ t)) (fun t => momentum n (γ t) (deriv γ t)) := by
  constructor
  · intro hs η hη
    exact (firstVariation h hη.1).unique (hs η hη)
  · intro hw η hη
    exact (firstVariation h hη.1).congr_deriv (hw η hη)

/-- Euler-Lagrange in any regular parameter. In particular the normalized
optical momentum acquires a continuous derivative. -/
theorem stationary_iff_eulerLagrange (h : RegularSegment n γ a b) :
    Stationary n γ a b ↔ ∀ t ∈ Ioo a b,
      HasDerivAt (fun u => (n (γ u) / ‖deriv γ u‖) • deriv γ u)
        (‖deriv γ t‖ • ∇ n (γ t)) t := by
  rw [stationary_iff_weak h]
  refine weak_iff_hasDerivAt h.lt ?_ ?_
  · intro t ht
    exact (force_continuousAt (h.diff t ht).continuousAt (h.velocity t ht)
      (h.index t ht)).continuousWithinAt
  · intro t ht
    exact (momentum_continuousAt (h.diff t ht).continuousAt (h.velocity t ht)
      (h.regular t ht) (h.index t ht).continuousAt).continuousWithinAt

/-- The optical ray equation in the arc-length parameter, including the
identification of the velocity as the derivative of the position. -/
def IsRayOn (n : E → ℝ) (x v : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (v t) t ∧
    HasDerivAt (fun u => n (x u) • v u) (∇ n (x t)) t

/-- Fermat's principle in unit-speed parametrization, in both directions. -/
theorem stationary_iff_arc (h : RegularSegment n γ a b)
    (hu : ∀ t ∈ Icc a b, ‖deriv γ t‖ = 1) :
    Stationary n γ a b ↔
      ∀ t ∈ Ioo a b, HasDerivAt (fun u => n (γ u) • deriv γ u) (∇ n (γ t)) t := by
  rw [stationary_iff_eulerLagrange h]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  have he : (fun u => (n (γ u) / ‖deriv γ u‖) • deriv γ u) =ᶠ[𝓝 t]
      fun u => n (γ u) • deriv γ u := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu'
    rw [hu u hu', div_one]
  rw [hu t (Ioo_subset_Icc_self ht), one_smul]
  exact ⟨fun hd => hd.congr_of_eventuallyEq he.symm, fun hd => hd.congr_of_eventuallyEq he⟩

theorem stationary_iff_isRayOn (h : RegularSegment n γ a b)
    (hu : ∀ t ∈ Icc a b, ‖deriv γ t‖ = 1) :
    Stationary n γ a b ↔ IsRayOn n γ (deriv γ) (Ioo a b) := by
  rw [stationary_iff_arc h hu]
  exact ⟨fun hd t ht => ⟨(h.diff t (Ioo_subset_Icc_self ht)).hasDerivAt, hd t ht⟩,
    fun hr t ht => (hr t ht).2⟩

/-- No stationarity hypothesis needs to be added to an extremum principle. -/
theorem fermat_of_extremal (h : RegularSegment n γ a b)
    (hu : ∀ t ∈ Icc a b, ‖deriv γ t‖ = 1)
    (he : ∀ η, IsTest a b η → IsLocalExtr (fun e => opticalTime n (vary γ η e) a b) 0) :
    ∀ t ∈ Ioo a b, HasDerivAt (fun u => n (γ u) • deriv γ u) (∇ n (γ t)) t :=
  (stationary_iff_arc h hu).mp (stationary_of_extremal h he)

end SeedCore.V5.B5Ray
