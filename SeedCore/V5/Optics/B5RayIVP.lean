import SeedCore.V5.Optics.B5RayInvariants
import SeedCore.V5.Optics.B5RayGlobalODE
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Initial-value problems. Local solutions are unique as functions on an open
interval. Global existence uses the compact cylinder determined by the
initial position, elapsed time and the propagated unit speed. It requires
neither global Lipschitz bounds nor a uniform positive lower bound for n.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : E → ℝ} {q w : E} {s : ℝ} {I : Set ℝ} {φ : ℝ → E × E}

section Local

variable [CompleteSpace E]

/-- Initial data and the explicit second-order equation on a time interval. -/
def SecondOrderIVP (n : E → ℝ) (s : ℝ) (q w : E) (I : Set ℝ) (x : ℝ → E) : Prop :=
  x s = q ∧ deriv x s = w ∧ ∀ t ∈ I, DifferentiableAt ℝ x t ∧
    HasDerivAt (deriv x) (acceleration n (x t) (deriv x t)) t

theorem SecondOrderIVP.solves {x : ℝ → E} (h : SecondOrderIVP n s q w I x) :
    SolvesOn (rayField n) (fun u => (x u, deriv x u)) I :=
  fun t ht => (h.2.2 t ht).1.hasDerivAt.prodMk (h.2.2 t ht).2

theorem field_second_order (h : SolvesOn (rayField n) φ I) (ho : IsOpen I) (hs : s ∈ I)
    (hz : φ s = (q, w)) : SecondOrderIVP n s q w I (fun t => (φ t).1) := by
  let x : ℝ → E := fun t => (φ t).1
  have he : EqOn (deriv x) (fun t => (φ t).2) I := fun t ht => (field_position h t ht).deriv
  refine ⟨congrArg Prod.fst hz, (he hs).trans (congrArg Prod.snd hz), ?_⟩
  intro t ht
  refine ⟨(field_position h t ht).differentiableAt, ?_⟩
  change HasDerivAt (deriv x) (acceleration n (φ t).1 (deriv x t)) t
  rw [he ht]
  exact (field_velocity h t ht).congr_of_eventuallyEq (he.eventuallyEq_of_mem (ho.mem_nhds ht))

theorem secondOrder_iff_ray {x : ℝ → E} (hn : ∀ t ∈ I, DifferentiableAt ℝ n (x t))
    (hp : ∀ t ∈ I, 0 < n (x t)) :
    SecondOrderIVP n s q w I x ↔ x s = q ∧ deriv x s = w ∧ IsRayOn n x (deriv x) I := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, (solves_iff_ray (φ := fun u => (x u, deriv x u)) hn hp).mp h.solves⟩
  · rintro ⟨hx, hv, h⟩
    exact ⟨hx, hv, fun t ht => ⟨(h t ht).1.differentiableAt, h.velocity hn hp t ht⟩⟩

/-- Only regularity and positivity at the initial position are needed for
local existence. All competing solutions of the explicit equation on the
chosen interval agree with the resulting position and velocity. -/
theorem local_ray (hn : ContDiffAt ℝ 2 n q) (hp : 0 < n q) (w : E) (s : ℝ) :
    ∃ ε > (0 : ℝ), ∃ x : ℝ → E,
      SecondOrderIVP n s q w (Ioo (s - ε) (s + ε)) x ∧
      IsRayOn n x (deriv x) (Ioo (s - ε) (s + ε)) ∧
      (∀ t ∈ Ioo (s - ε) (s + ε), ContDiffAt ℝ 2 n (x t) ∧ 0 < n (x t)) ∧
      ∀ y, SecondOrderIVP n s q w (Ioo (s - ε) (s + ε)) y →
        EqOn y x (Ioo (s - ε) (s + ε)) ∧ EqOn (deriv y) (deriv x) (Ioo (s - ε) (s + ε)) := by
  obtain ⟨r, hr, φ, hz, hd, _⟩ := localODE (rayField_contDiffAt (z := (q, w)) hn hp) s
  have hs : s ∈ Ioo (s - r) (s + r) := by simp [hr]
  have hev : ∀ᶠ u in 𝓝 q, ContDiffAt ℝ 2 n u ∧ 0 < n u :=
    (hn.eventually (by simp)).and (hn.continuousAt.eventually (lt_mem_nhds hp))
  have hc : Tendsto (fun u => (φ u).1) (𝓝 s) (𝓝 q) := by
    simpa only [hz] using (field_position hd s hs).continuousAt.tendsto
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((isOpen_Ioo.eventually_mem hs).and (hc.eventually hev))
  rw [Real.ball_eq_Ioo] at h
  let J := Ioo (s - ε) (s + ε)
  let x : ℝ → E := fun t => (φ t).1
  have hs' : s ∈ J := by simp [J, hε]
  have hd' : SolvesOn (rayField n) φ J := hd.mono (fun t ht => (h t ht).1)
  have hx : SecondOrderIVP n s q w J x := field_second_order hd' isOpen_Ioo hs' hz
  have hn' (t : ℝ) (ht : t ∈ J) := (h t ht).2
  have hray := (secondOrder_iff_ray (x := x)
    (fun t ht => (hn' t ht).1.differentiableAt two_ne_zero)
    (fun t ht => (hn' t ht).2)).mp hx
  refine ⟨ε, hε, x, hx, hray.2.2, hn', ?_⟩
  intro y hy
  have he := hx.solves.unique hy.solves isOpen_Ioo isPreconnected_Ioo
    (fun t ht => rayField_contDiffAt (hn' t ht).1 (hn' t ht).2) hs'
    (Prod.ext (hx.1.trans hy.1.symm) (hx.2.1.trans hy.2.1.symm))
  exact ⟨fun _ ht => congrArg Prod.fst (he ht).symm, fun _ ht => congrArg Prod.snd (he ht).symm⟩

/-- Exact local uniqueness on the actual domain, avoiding equality of
unconstrained values outside the interval. -/
theorem existsUnique_local_secondOrder (hn : ContDiffAt ℝ 2 n q) (hp : 0 < n q)
    (w : E) (s : ℝ) :
    ∃ ε > (0 : ℝ), ∃! X : Ioo (s - ε) (s + ε) → E,
      ∃ x : ℝ → E, SecondOrderIVP n s q w (Ioo (s - ε) (s + ε)) x ∧
        ∀ t : Ioo (s - ε) (s + ε), X t = x t := by
  obtain ⟨ε, hε, x, hx, _, _, hu⟩ := local_ray hn hp w s
  refine ⟨ε, hε, fun t => x t, ⟨x, hx, fun _ => rfl⟩, ?_⟩
  rintro Y ⟨y, hy, he⟩
  exact funext fun t => (he t).trans ((hu y hy).1 t.property)

/-- Specialization to a possibly singular spherical index away from its
centre. Regularity of the one-dimensional profile at the starting radius
suffices. -/
theorem existsUnique_local_radial {ρ : ℝ → ℝ} (hq : q ≠ 0)
    (hρ : ContDiffAt ℝ 2 ρ ‖q‖) (hp : 0 < ρ ‖q‖) (w : E) (s : ℝ) :
    ∃ ε > (0 : ℝ), ∃! X : Ioo (s - ε) (s + ε) → E,
      ∃ x : ℝ → E, SecondOrderIVP (radial ρ) s q w (Ioo (s - ε) (s + ε)) x ∧
        ∀ t : Ioo (s - ε) (s + ε), X t = x t :=
  existsUnique_local_secondOrder (radial_contDiffAt hq hρ) hp w s

end Local

section Global

variable [FiniteDimensional ℝ E]

/-- Every solution lies in the product of a closed position ball and the
closed unit velocity ball up to any fixed finite time, in both directions. -/
theorem compactControl_ray (hn : ContDiff ℝ 2 n) (hp : ∀ x, 0 < n x)
    (q : E) (hw : ‖w‖ = 1) (s : ℝ) :
    CompactControl (rayField n) s (q, w) := by
  intro T _
  refine ⟨closedBall q T ×ˢ closedBall (0 : E) 1,
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _),
    fun z _ => rayField_contDiffAt hn.contDiffAt (hp _), ?_⟩
  intro J ψ h t ht hT
  have hd (u : ℝ) (_ : u ∈ J) : DifferentiableAt ℝ n (ψ u).1 :=
    hn.differentiable two_ne_zero _
  have hx := (solves_iff_ray (φ := ψ) hd (fun _ _ => hp _)).mp h.solves
  have hu := hx.unit_speed h.isOpen h.connected hd (fun _ _ => hp _) h.initialTime
    (by simpa only [h.initial] using hw)
  have hb := hx.distance_le h.connected hu h.initialTime ht
  rw [h.initial] at hb
  exact ⟨mem_closedBall.mpr (le_trans hb hT.le),
    mem_closedBall.mpr (by rw [dist_zero_right]; exact (hu t ht).le)⟩

/-- Global existence and uniqueness of the position-velocity pair in the
original optical momentum equation, with arbitrary initial time. -/
theorem existsUnique_global_ray (hn : ContDiff ℝ 2 n) (hp : ∀ x, 0 < n x)
    (q : E) (hw : ‖w‖ = 1) (s : ℝ) :
    ∃! ψ : ℝ → E × E, ψ s = (q, w) ∧
      IsRayOn n (fun t => (ψ t).1) (fun t => (ψ t).2) univ := by
  have hφ (ψ : ℝ → E × E) : (∀ t, HasDerivAt ψ (rayField n (ψ t)) t) ↔
      IsRayOn n (fun t => (ψ t).1) (fun t => (ψ t).2) univ := by
    rw [← solves_iff_ray (φ := ψ) (fun _ _ => hn.differentiable two_ne_zero _)
      (fun _ _ => hp _)]
    exact ⟨fun h t _ => h t, fun h t => h t (mem_univ _)⟩
  obtain ⟨ψ, ⟨hz, hψ⟩, hu⟩ := globalODE_of_compactControl
    (rayField_contDiffAt (z := (q, w)) hn.contDiffAt (hp _))
    (compactControl_ray hn hp q hw s)
  exact ⟨ψ, ⟨hz, (hφ ψ).mp hψ⟩, fun χ h => hu χ ⟨h.1, (hφ χ).mpr h.2⟩⟩

/-- The second-order Cauchy problem itself, with no speed assumption in
the solution predicate. -/
theorem existsUnique_global_secondOrder (hn : ContDiff ℝ 2 n) (hp : ∀ x, 0 < n x)
    (q : E) (hw : ‖w‖ = 1) (s : ℝ) :
    ∃! x : ℝ → E, SecondOrderIVP n s q w univ x := by
  obtain ⟨ψ, ⟨hz, hψ⟩, hu⟩ := existsUnique_global_ray hn hp q hw s
  have hd : SolvesOn (rayField n) ψ univ :=
    hψ.solves (fun _ _ => hn.differentiable two_ne_zero _) (fun _ _ => hp _)
  refine ⟨fun t => (ψ t).1, field_second_order hd isOpen_univ (mem_univ _) hz, ?_⟩
  intro y hy
  have he := hu (fun t => (y t, deriv y t))
    ⟨Prod.ext hy.1 hy.2.1, ((secondOrder_iff_ray (x := y)
      (fun _ _ => hn.differentiable two_ne_zero _) (fun _ _ => hp _)).mp hy).2.2⟩
  exact funext fun t => congrArg Prod.fst (congrFun he t)

end Global

end SeedCore.V5.B5Ray
