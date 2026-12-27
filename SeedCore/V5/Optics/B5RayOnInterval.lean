import SeedCore.V5.Optics.B5RayFermat
import SeedCore.V5.Optics.B5RaySingular

/-!
Variational uniqueness on open intervals. The competitor need only be a C¹
unit-speed stationary curve. Regularity of the medium is required along the
reference solution. Near a coincidence it holds for both curves by continuity.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : E → ℝ} {x y : ℝ → E} {s t : ℝ} {I : Set ℝ} {q w : E}

/-- A variational solution on the actual time interval. -/
structure FermatOn (n : E → ℝ) (x : ℝ → E) (I : Set ℝ) : Prop where
  diff : ∀ t ∈ I, DifferentiableAt ℝ x t
  velocity : ∀ t ∈ I, ContinuousAt (deriv x) t
  unit : ∀ t ∈ I, ‖deriv x t‖ = 1
  tests : ∀ a b, a < b → Icc a b ⊆ I → Stationary n x a b

theorem fermatOn_univ : FermatOn n x univ ↔ FermatArc n x := by
  constructor
  · intro h
    exact ⟨contDiff_one_iff_deriv.mpr ⟨fun u => h.diff u (mem_univ _),
      continuous_iff_continuousAt.mpr fun u => h.velocity u (mem_univ _)⟩,
      fun u => h.unit u (mem_univ _), fun a b hab => h.tests a b hab (subset_univ _)⟩
  · rintro ⟨hx, hu, hs⟩
    exact ⟨fun u _ => (contDiff_one_iff_deriv.mp hx).1 u,
      fun _ _ => (contDiff_one_iff_deriv.mp hx).2.continuousAt,
      fun u _ => hu u, fun a b hab _ => hs a b hab⟩

variable [CompleteSpace E]

/-- At every regular point of the medium crossed by the stationary curve,
a sufficiently small closed segment yields the second-order equation. -/
theorem FermatOn.field_at (h : FermatOn n x I) (ho : IsOpen I) (ht : t ∈ I)
    (hn : ContDiffAt ℝ 1 n (x t)) (hp : 0 < n (x t)) :
    HasDerivAt (fun u => (x u, deriv x u)) (rayField n (x t, deriv x t)) t := by
  have he : ∀ᶠ u in 𝓝 t, u ∈ I ∧ ContDiffAt ℝ 1 n (x u) ∧ 0 < n (x u) :=
    (ho.eventually_mem ht).and ((h.diff t ht).continuousAt.eventually
      ((hn.eventually (by simp)).and (hn.continuousAt.eventually (lt_mem_nhds hp))))
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.mp he
  rw [Real.closedBall_eq_Icc] at hb
  have hsub : Icc (t - r) (t + r) ⊆ I := fun _ hu => (hb hu).1
  have hseg : RegularSegment n x (t - r) (t + r) := by
    refine ⟨by linarith, fun u hu => h.diff u (hsub hu),
      fun u hu => h.velocity u (hsub hu), ?_, fun _ hu => (hb hu).2.1, fun _ hu => (hb hu).2.2⟩
    intro u hu
    exact norm_ne_zero_iff.mp (by rw [h.unit u (hsub hu)]; exact one_ne_zero)
  have heq := (stationary_second_order hseg (fun u hu => h.unit u (hsub hu))).mp
    (h.tests _ _ hseg.lt hsub)
  exact (h.diff t ht).hasDerivAt.prodMk (heq t ⟨by linarith, by linarith⟩)

theorem SecondOrderIVP.fermatOn (h : SecondOrderIVP n s q w I x)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I) (hw : ‖w‖ = 1)
    (hn : ∀ t ∈ I, ContDiffAt ℝ 1 n (x t)) (hp : ∀ t ∈ I, 0 < n (x t)) :
    FermatOn n x I := by
  have hd (t : ℝ) (ht : t ∈ I) := (hn t ht).differentiableAt one_ne_zero
  have hr := ((secondOrder_iff_ray hd hp).mp h).2.2
  have hu := hr.unit_speed ho hc hd hp hs (by rwa [h.2.1])
  refine ⟨fun t ht => (h.2.2 t ht).1, fun t ht => (h.2.2 t ht).2.continuousAt, hu, ?_⟩
  intro a b hab hsub
  have hseg : RegularSegment n x a b := by
    refine ⟨hab, fun u h' => (h.2.2 u (hsub h')).1,
      fun u h' => (h.2.2 u (hsub h')).2.continuousAt, ?_, fun u h' => hn u (hsub h'),
      fun u h' => hp u (hsub h')⟩
    intro u h'
    exact norm_ne_zero_iff.mp (by rw [hu u (hsub h')]; exact one_ne_zero)
  exact (stationary_iff_isRayOn hseg (fun u h' => hu u (hsub h'))).mpr
    (fun u h' => hr u (hsub (Ioo_subset_Icc_self h')))

/-- A regular reference solution is unique even among stationary curves for
which no regularity or positivity of the index has been postulated. -/
theorem SecondOrderIVP.unique_fermatOn (h : SecondOrderIVP n s q w I x)
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I)
    (hn : ∀ t ∈ I, ContDiffAt ℝ 2 n (x t)) (hp : ∀ t ∈ I, 0 < n (x t))
    (hy : FermatOn n y I) (hy₀ : y s = q) (hy₁ : deriv y s = w) :
    EqOn y x I ∧ EqOn (deriv y) (deriv x) I := by
  let X : ℝ → E × E := fun u => (x u, deriv x u)
  let Y : ℝ → E × E := fun u => (y u, deriv y u)
  let U := {u | u ∈ I ∧ X u = Y u}
  have hX : SolvesOn (rayField n) X I := h.solves
  have hY : ContinuousOn Y I := fun u hu =>
    ((hy.diff u hu).continuousAt.prodMk (hy.velocity u hu)).continuousWithinAt
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro u ⟨hui, heq⟩
    have e : y u = x u := congrArg Prod.fst heq.symm
    have ht : Tendsto y (𝓝 u) (𝓝 (x u)) := by rw [← e]; exact (hy.diff u hui).continuousAt
    let J := {r | r ∈ I ∧ ContDiffAt ℝ 2 n (y r) ∧ 0 < n (y r)}
    have hj : J ∈ 𝓝 u := inter_mem (ho.mem_nhds hui) (ht.eventually
      (((hn u hui).eventually (by simp)).and
        ((hn u hui).continuousAt.eventually (lt_mem_nhds (hp u hui)))))
    have hd : SolvesOn (rayField n) Y J :=
      fun r hr => hy.field_at ho hr.1 (hr.2.1.of_le one_le_two) hr.2.2
    have he := (hX.mono (show J ⊆ I from fun _ hr => hr.1)).unique_near hd hj
      (rayField_contDiffAt (hn u hui) (hp u hui)) heq
    exact inter_mem (ho.mem_nhds hui) he
  have heq : EqOn X Y U := fun _ ht => ht.2
  have hub : closure U ∩ I ⊆ U := by
    have he : EqOn X Y (closure U ∩ I) := heq.of_subset_closure
      (hX.continuousOn.mono inter_subset_right) (hY.mono inter_subset_right) (fun _ ht => ⟨subset_closure ht, ht.1⟩) inter_subset_left
    exact fun _ ht => ⟨ht.2, he ht⟩
  have hs' : s ∈ U := ⟨hs, Prod.ext (h.1.trans hy₀.symm) (h.2.1.trans hy₁.symm)⟩
  have hall := hc.subset_of_closure_inter_subset hu ⟨s, hs, hs'⟩ hub
  exact ⟨fun _ ht => congrArg Prod.fst (hall ht).2.symm,
    fun _ ht => congrArg Prod.snd (hall ht).2.symm⟩

/-- Local well-posedness of the variational problem in arc length. -/
theorem existsUnique_local_fermat (hn : ContDiffAt ℝ 2 n q) (hp : 0 < n q)
    (hw : ‖w‖ = 1) (s : ℝ) :
    ∃ ε > (0 : ℝ), ∃! X : Ioo (s - ε) (s + ε) → E,
      ∃ x : ℝ → E, x s = q ∧ deriv x s = w ∧ FermatOn n x (Ioo (s - ε) (s + ε)) ∧
        ∀ t : Ioo (s - ε) (s + ε), X t = x t := by
  obtain ⟨ε, hε, x, hx, _, he, _⟩ := local_ray hn hp w s
  have hs : s ∈ Ioo (s - ε) (s + ε) := by simp [hε]
  have hf := hx.fermatOn isOpen_Ioo isPreconnected_Ioo hs hw
    (fun u hu => (he u hu).1.of_le one_le_two) (fun u hu => (he u hu).2)
  refine ⟨ε, hε, fun t => x t, ⟨x, hx.1, hx.2.1, hf, fun _ => rfl⟩, ?_⟩
  rintro Y ⟨y, hy, hv, hf', he'⟩
  have hu := hx.unique_fermatOn isOpen_Ioo isPreconnected_Ioo hs
    (fun t ht => (he t ht).1) (fun t ht => (he t ht).2) hf' hy hv
  exact funext fun t => (he' t).trans (hu.1 t.property)

/-- Local existence and uniqueness in the original momentum law. The speed
is arbitrary here, since this statement concerns the ODE alone. -/
theorem existsUnique_local_ray (hn : ContDiffAt ℝ 2 n q) (hp : 0 < n q)
    (w : E) (s : ℝ) :
    ∃ ε > (0 : ℝ), ∃! X : Ioo (s - ε) (s + ε) → E × E,
      ∃ x v : ℝ → E, x s = q ∧ v s = w ∧ IsRayOn n x v (Ioo (s - ε) (s + ε)) ∧
        ∀ t : Ioo (s - ε) (s + ε), X t = (x t, v t) := by
  obtain ⟨ε, hε, x, hx, hr, he, _⟩ := local_ray hn hp w s
  have hs : s ∈ Ioo (s - ε) (s + ε) := by simp [hε]
  refine ⟨ε, hε, fun t => (x t, deriv x t), ⟨x, deriv x, hx.1, hx.2.1, hr, fun _ => rfl⟩, ?_⟩
  rintro Y ⟨y, v, hy, hv, hr', he'⟩
  have hu := hr.unique_of_regular hr' isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (he t ht).1) (fun t ht => (he t ht).2) hs
    (hx.1.trans hy.symm) (hx.2.1.trans hv.symm)
  exact funext fun t => (he' t).trans (Prod.ext (hu.1 t.property).symm (hu.2 t.property).symm)

end SeedCore.V5.B5Ray
