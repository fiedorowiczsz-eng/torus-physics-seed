import SeedCore.V5.EYMH.B4BirkTheorem
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! On an orthogonal areal chart the new time is a function of time alone. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Filter Topology Metric

theorem plane_ball {p q : Plane} {δ : ℝ} :
    q ∈ ball p δ ↔ q.1 ∈ ball p.1 δ ∧ q.2 ∈ ball p.2 δ := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, mem_ball, mem_ball]

/-- Vanishing radial derivative gives a single time function on a local rectangle. -/
theorem time_slice {p : Plane} {δ : ℝ} (hδ : 0 < δ)
    {T f : Plane → ℝ} (ht : ∀ q ∈ ball p δ, HasFDerivAt T (form (f q) 0) q)
    (q : Plane) (hq : q ∈ ball p δ) :
    T q = T (q.1, p.2) ∧ HasDerivAt (fun s => T (s, p.2)) (f q) q.1 := by
  have he (z : Plane) (hz : z ∈ ball p δ) : T z = T (z.1, p.2) := by
    have hd (s : ℝ) (hs : s ∈ ball p.2 δ) : HasDerivAt (fun y => T (z.1, y)) 0 s := by
      have hh := ht (z.1, s) (plane_ball.mpr ⟨(plane_ball.mp hz).1, hs⟩)
      have hd' := (hasDerivAt_const s z.1).prodMk (hasDerivAt_id' s)
      simpa [Function.comp_def, form_apply] using hh.comp_hasDerivAt s hd'
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball p.2 δ).isPreconnected
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) (plane_ball.mp hz).2 (mem_ball_self hδ)
  have heq : (fun s => T (s, p.2)) =ᶠ[𝓝 q.1] fun s => T (s, q.2) := by
    filter_upwards [isOpen_ball.mem_nhds (plane_ball.mp hq).1] with s hs
    exact (he (s, q.2) (plane_ball.mpr ⟨hs, (plane_ball.mp hq).2⟩)).symm
  have hd : HasDerivAt (fun s => T (s, q.2)) (f q) q.1 := by
    have hd' := (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    simpa [Function.comp_def, form_apply] using (ht q hq).comp_hasDerivAt q.1 hd'
  exact ⟨he q hq, hd.congr_of_eventuallyEq heq⟩

namespace Areal

variable {m : Areal} {U : Set Plane} {p : Plane} {M k : ℝ}

theorem diagonal_nonzero (hd : 0 < m.D p) (hx : m.X p = 0) : m.A p ≠ 0 := by
  intro ha
  simp [D, ha, hx] at hd

theorem diagonal_radial (hd : 0 < m.D p) (hx : m.X p = 0) (hf : m.F p = rn M k p.2) :
    m.B p = 1 / rn M k p.2 := by
  have ha := diagonal_nonzero hd hx
  rw [← hf, F, one_div, inv_div]
  field_simp
  simp [D, hx, mul_comm]

/-- The factor left by the `tt` equation is exactly the square of a positive time
derivative. The interval and a smooth strictly increasing primitive are exhibited. -/
def ReparametrizedAt (m : Areal) (U : Set Plane) (M k : ℝ) (p : Plane) : Prop :=
  ∃ (δ : ℝ) (τ : ℝ → ℝ), 0 < δ ∧ ball p δ ⊆ U ∧ ContDiffOn ℝ 3 τ (ball p.1 δ) ∧
    StrictMonoOn τ (ball p.1 δ) ∧ ∀ q ∈ ball p δ,
      HasDerivAt τ (Real.sqrt (m.D q)) q.1 ∧ 0 < deriv τ q.1 ∧
      m.A q = rn M k q.2 * (deriv τ q.1) ^ 2 ∧ m.X q = 0 ∧
      m.B q = 1 / rn M k q.2 ∧ m.PullbackAt (canonical M k) (fun z => τ z.1) q

theorem Solves.time_only (he : m.Solves k U) (h : m.RegularOn U)
    (hx : ∀ q ∈ U, m.X q = 0) (hf : ∀ q ∈ U, m.F q = rn M k q.2)
    (hp : p ∈ U) : m.ReparametrizedAt U M k p := by
  have ha := diagonal_nonzero (h.lorentz p hp) (hx p hp)
  obtain ⟨T, e, ht, hd⟩ := he.diagonal_chart h hp ha
  obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds ht.center)
  have hs : ball p δ ⊆ U := hv.trans ht.subset
  let τ := fun s : ℝ => T (s, p.2)
  have hτ (q : Plane) (hq : q ∈ ball p δ) :
      HasFDerivAt T (form (m.root 1 q) 0) q := by
    simpa [shift, hx q (hs hq)] using (hd q (hv hq)).2
  have hsl := time_slice hδ hτ
  have hder (q : Plane) (hq : q ∈ ball p δ) : HasDerivAt τ (m.root 1 q) q.1 :=
    (hsl q hq).2
  have hpos (q : Plane) (hq : q ∈ ball p δ) : 0 < deriv τ q.1 := by
    rw [(hder q hq).deriv]
    exact root_pos (h.lorentz q (hs hq))
  have hT : ContDiffOn ℝ 3 T e.source := by
    have ht' := ht.smooth.fst
    rw [ht.map_eq] at ht'
    exact ht'
  have hc : ContDiffOn ℝ 3 τ (ball p.1 δ) := by
    have hi : ContDiffOn ℝ 3 (fun s : ℝ => (s, p.2)) (ball p.1 δ) :=
      contDiffOn_id.prodMk contDiffOn_const
    exact hT.comp hi fun _ hy => hv (plane_ball.mpr ⟨hy, mem_ball_self hδ⟩)
  refine ⟨δ, τ, hδ, hs, hc, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_ball p.1 δ) hc.continuousOn
    intro s hss
    exact hpos (s, p.2) (plane_ball.mpr ⟨interior_subset hss, mem_ball_self hδ⟩)
  · intro q hq
    have hu := hs hq
    have hl := h.lorentz q hu
    refine ⟨?_, hpos q hq, ?_, hx q hu, diagonal_radial hl (hx q hu) (hf q hu), ?_⟩
    · simpa [root] using hder q hq
    · rw [(hder q hq).deriv, root_sq hl (one_pow _), ← hf q hu, F, div_mul_cancel₀ _ hl.ne']
    · have hloc : (fun z : Plane => τ z.1) =ᶠ[𝓝 q] T := by
        filter_upwards [isOpen_ball.mem_nhds hq] with z hz
        exact (hsl z hz).1.symm
      exact pullback_diagonal hl (hd q (hv hq)).1 (hf q hu)
        ((hd q (hv hq)).2.congr_of_eventuallyEq hloc)

/-- Diagonal specialization with uniqueness of the same mass for all local time charts. -/
theorem birkhoff_diagonal (h : m.RegularOn U) (he : m.Solves k U) (hx : ∀ q ∈ U, m.X q = 0) :
    ∃! M, m.Classification U M k ∧ ∀ p ∈ U, m.ReparametrizedAt U M k p := by
  obtain ⟨M, hm, hu⟩ := birkhoff h he
  exact ⟨M, ⟨hm, fun _ hp => he.time_only h hx hm.radial hp⟩, fun _ hn => hu _ hn.1⟩

/-- Usual positive diagonal gauge: all local charts are static, with one common mass. -/
theorem birkhoff_static_diagonal (h : m.RegularOn U) (he : m.Solves k U)
    (hx : ∀ q ∈ U, m.X q = 0) (ha : ∀ q ∈ U, 0 < m.A q) :
    ∃! M, ∀ p ∈ U, m.mass k p = M ∧ m.B p = 1 / rn M k p.2 ∧
      m.StaticAt U M k p ∧ m.ReparametrizedAt U M k p := by
  obtain ⟨M, ⟨hm, ht⟩, _⟩ := birkhoff_diagonal h he hx
  refine ⟨M, fun p hp => ?_, ?_⟩
  · have hd := h.lorentz p hp
    exact ⟨hm.constant p hp, diagonal_radial hd (hx p hp) (hm.radial p hp),
      (hm.static p hp).mpr (div_pos (ha p hp) hd), ht p hp⟩
  · intro N hn
    obtain ⟨p, hp⟩ := h.connected.nonempty
    exact (hn p hp).1.symm.trans (hm.constant p hp)

end Areal
end SeedCore.V5.B4Birk
