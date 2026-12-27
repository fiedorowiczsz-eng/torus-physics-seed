import SeedCore.V5.Optics.B5RayIVP

/-!
End-to-end formulation on the whole time axis. A Fermat arc is defined
solely by its C¹ regularity, arc-length parameter, and tests of the optical
time on every finite segment. The ODE yields its existence, uniqueness
and the additional C² regularity.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : E → ℝ} {x : ℝ → E} {s : ℝ} {q w : E}

/-- A geometric ray defined variationally, without an equation of motion. -/
def FermatArc (n : E → ℝ) (x : ℝ → E) : Prop :=
  ContDiff ℝ 1 x ∧ (∀ t, ‖deriv x t‖ = 1) ∧ ∀ a b : ℝ, a < b → Stationary n x a b

theorem regular_of_unit_speed (hn : ∀ t, ContDiffAt ℝ 1 n (x t))
    (hp : ∀ t, 0 < n (x t)) (hx : ContDiff ℝ 1 x) (hu : ∀ t, ‖deriv x t‖ = 1)
    {a b : ℝ} (hab : a < b) : RegularSegment n x a b :=
  ⟨hab, fun t _ => (contDiff_one_iff_deriv.mp hx).1 t,
    fun _ _ => (contDiff_one_iff_deriv.mp hx).2.continuousAt,
    fun t _ => norm_ne_zero_iff.mp (by rw [hu t]; exact one_ne_zero),
    fun t _ => hn t, fun t _ => hp t⟩

section Equivalence

variable [CompleteSpace E]

theorem FermatArc.isRayOn (h : FermatArc n x)
    (hn : ∀ t, ContDiffAt ℝ 1 n (x t)) (hp : ∀ t, 0 < n (x t)) :
    IsRayOn n x (deriv x) univ := by
  intro t _
  have hab : t - 1 < t + 1 := by linarith
  have hr := regular_of_unit_speed hn hp h.1 h.2.1 hab
  exact ((stationary_iff_isRayOn hr (fun u _ => h.2.1 u)).mp (h.2.2 _ _ hab)) t
    ⟨by linarith, by linarith⟩

theorem SecondOrderIVP.contDiff_two (h : SecondOrderIVP n s q w univ x)
    (hn : ∀ t, ContDiffAt ℝ 2 n (x t)) (hp : ∀ t, 0 < n (x t)) :
    ContDiff ℝ 2 x := by
  have hx : Differentiable ℝ x := fun t => (h.2.2 t (mem_univ t)).1
  have hv : Differentiable ℝ (deriv x) := fun t => (h.2.2 t (mem_univ t)).2.differentiableAt
  have hc : Continuous (deriv (deriv x)) := by
    have he : deriv (deriv x) = fun t => (rayField n (x t, deriv x t)).2 :=
      funext fun t => (h.2.2 t (mem_univ t)).2.deriv
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro t
    have hF := rayField_contDiffAt (z := (x t, deriv x t)) (hn t) (hp t)
    exact (hF.continuousAt.comp (f := fun u => (x u, deriv x u)) (x := t)
      ((hx t).continuousAt.prodMk (hv t).continuousAt)).snd
  change ContDiff ℝ (1 + 1) x
  exact contDiff_succ_iff_deriv.mpr ⟨hx, by simp, contDiff_one_iff_deriv.mpr ⟨hv, hc⟩⟩

theorem SecondOrderIVP.fermatArc (h : SecondOrderIVP n s q w univ x)
    (hn : ∀ t, ContDiffAt ℝ 2 n (x t)) (hp : ∀ t, 0 < n (x t)) (hw : ‖w‖ = 1) :
    FermatArc n x := by
  have hd (t : ℝ) (_ : t ∈ (univ : Set ℝ)) := (hn t).differentiableAt two_ne_zero
  have hr := ((secondOrder_iff_ray hd (fun t _ => hp t)).mp h).2.2
  have hu (t : ℝ) : ‖deriv x t‖ = 1 :=
    hr.unit_speed isOpen_univ isPreconnected_univ hd (fun u _ => hp u)
      (mem_univ s) (by rwa [h.2.1]) t (mem_univ t)
  have hc : ContDiff ℝ 1 x := (h.contDiff_two hn hp).of_le one_le_two
  refine ⟨hc, hu, fun a b hab => ?_⟩
  have hs := regular_of_unit_speed (fun u => (hn u).of_le one_le_two) hp hc hu hab
  exact (stationary_iff_isRayOn hs (fun t _ => hu t)).mpr (fun t _ => hr t (mem_univ _))

/-- Equivalence of the variational initial-value problem and the explicit
second-order problem. -/
theorem fermatArc_iff_secondOrder (hn : ∀ t, ContDiffAt ℝ 2 n (x t))
    (hp : ∀ t, 0 < n (x t)) (hw : ‖w‖ = 1) :
    (x s = q ∧ deriv x s = w ∧ FermatArc n x) ↔ SecondOrderIVP n s q w univ x := by
  refine ⟨?_, fun h => ⟨h.1, h.2.1, h.fermatArc hn hp hw⟩⟩
  rintro ⟨hx, hv, h⟩
  exact (secondOrder_iff_ray (x := x)
    (fun t _ => (hn t).differentiableAt two_ne_zero) (fun t _ => hp t)).mpr
    ⟨hx, hv, h.isRayOn (fun t => (hn t).of_le one_le_two) hp⟩

end Equivalence

variable [FiniteDimensional ℝ E]

/-- Global well-posedness of Fermat's principle in arc length, for every
positive C² index on the whole finite-dimensional Euclidean space. -/
theorem existsUnique_global_fermat (hn : ContDiff ℝ 2 n) (hp : ∀ x, 0 < n x)
    (q : E) (hw : ‖w‖ = 1) (s : ℝ) :
    ∃! x : ℝ → E, x s = q ∧ deriv x s = w ∧ FermatArc n x := by
  have he (y : ℝ → E) := fermatArc_iff_secondOrder (x := y) (n := n) (q := q) (s := s)
    (fun _ => hn.contDiffAt) (fun _ => hp _) hw
  obtain ⟨y, hy, hu⟩ := existsUnique_global_secondOrder hn hp q hw s
  exact ⟨y, (he y).mpr hy, fun z hz => hu z ((he z).mp hz)⟩

/-- The spherical specialization records the growth and angular-momentum
estimates for the same variational solution. -/
theorem global_fermat_spherical {ρ : ℝ → ℝ}
    (hn : ContDiff ℝ 2 (radial ρ : E → ℝ)) (hp : ∀ x : E, 0 < radial ρ x)
    (q : E) (hw : ‖w‖ = 1) (s : ℝ) :
    ∃! x : ℝ → E, x s = q ∧ deriv x s = w ∧ FermatArc (radial ρ) x ∧
      ContDiff ℝ 2 x ∧ (∀ t, dist (x t) q ≤ dist t s) ∧
      ∀ (A B : E →L[ℝ] ℝ) (t : ℝ),
        angular A B (radial ρ) (x t) (deriv x t) = angular A B (radial ρ) q w := by
  obtain ⟨y, ⟨hy, hv, hf⟩, hu⟩ := existsUnique_global_fermat hn hp q hw s
  have h := (fermatArc_iff_secondOrder (x := y) (n := radial ρ)
    (fun _ => hn.contDiffAt) (fun _ => hp _) hw).mp ⟨hy, hv, hf⟩
  have hr := hf.isRayOn (fun _ => hn.contDiffAt.of_le one_le_two) (fun _ => hp _)
  refine ⟨y, ⟨hy, hv, hf, h.contDiff_two (fun _ => hn.contDiffAt) (fun _ => hp _),
    fun t => ?_, fun A B t => ?_⟩, fun z hz => hu z ⟨hz.1, hz.2.1, hz.2.2.1⟩⟩
  · simpa only [hy] using hr.distance_le isPreconnected_univ (fun u _ => hf.2.1 u)
      (mem_univ s) (mem_univ t)
  · simpa only [hy, hv] using hr.angular_conserved A B isOpen_univ isPreconnected_univ
      (fun _ _ => hn.differentiable two_ne_zero _) (mem_univ s) (mem_univ t)

end SeedCore.V5.B5Ray
