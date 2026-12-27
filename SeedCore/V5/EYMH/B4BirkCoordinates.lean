import SeedCore.V5.EYMH.B4BirkForms
import SeedCore.V5.EYMH.B4BirkCharts

/-! Local coordinates on the original connected domain; no global primitive is assumed. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Filter Topology Metric

theorem chart_of_closed {p : Plane} {V U : Set Plane} (ho : IsOpen V) (hv : Convex ℝ V)
    (hp : p ∈ V) (hsub : V ⊆ U) {f g : Plane → ℝ}
    (hf : ContDiffOn ℝ 2 f V) (hg : ContDiffOn ℝ 2 g V)
    (hc : ∀ q ∈ V, fderiv ℝ f q er = fderiv ℝ g q et) (hn : ∀ q ∈ V, f q ≠ 0) :
    ∃ T e, IsTimeChart T e p U ∧
      ∀ q ∈ e.source, q ∈ V ∧ HasFDerivAt T (form (f q) (g q)) q := by
  obtain ⟨T, ht, hd⟩ := time_primitive ho hv hf hg hc
  have hn' (q : Plane) (hq : q ∈ V) : fderiv ℝ T q et ≠ 0 := by
    rw [(hd q hq).fderiv, form_et]
    exact hn q hq
  obtain ⟨e, he⟩ := time_chart ho hp ht hn'
  refine ⟨T, e, { he with subset := he.subset.trans hsub }, ?_⟩
  exact fun q hq => ⟨he.subset hq, hd q (he.subset hq)⟩

namespace Areal

variable {m : Areal} {p : Plane} {U V : Set Plane} {k : ℝ}

theorem RegularOn.restrict (h : m.RegularOn U) (ho : IsOpen V) (hv : Convex ℝ V)
    (hp : p ∈ V) (hsub : V ⊆ U) : m.RegularOn V :=
  ⟨ho, ⟨⟨p, hp⟩, hv.isPreconnected⟩, h.a.mono hsub, h.x.mono hsub, h.b.mono hsub,
    fun q hq => h.radius q (hsub hq), fun q hq => h.lorentz q (hsub hq)⟩

theorem RegularOn.small_ball (h : m.RegularOn U) (hp : p ∈ U)
    {f : Plane → ℝ} (hf : ContinuousAt f p) (hn : f p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ball p δ ⊆ U ∧ ∀ q ∈ ball p δ, f q ≠ 0 := by
  have hfn : {q | f q ≠ 0} ∈ 𝓝 p := hf.eventually_ne hn
  obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.mp (inter_mem (h.isOpen.mem_nhds hp) hfn)
  exact ⟨δ, hδ, fun _ hq => (hv hq).1, fun _ hq => (hv hq).2⟩

/-- Schwarzschild-type coordinate, locally wherever the radial invariant is nonzero. -/
theorem Solves.diagonal_chart (he : m.Solves k U) (h : m.RegularOn U) (hp : p ∈ U)
    (ha : m.A p ≠ 0) :
    ∃ T e, IsTimeChart T e p U ∧ ∀ q ∈ e.source,
      m.A q ≠ 0 ∧ HasFDerivAt T (form (m.root 1 q) (m.shift q)) q := by
  obtain ⟨δ, hδ, hs, hn⟩ := h.small_ball hp (h.smooth hp).a.continuousAt ha
  have hv := h.restrict isOpen_ball (convex_ball p δ) (mem_ball_self hδ) hs
  have hc (q : Plane) (hq : q ∈ ball p δ) :=
    (he.constraints h (hs hq)).shift_closed (hv.smooth hq) (hv.lorentz q hq) (hn q hq)
  obtain ⟨T, e, ht, hd⟩ := chart_of_closed isOpen_ball (convex_ball p δ) (mem_ball_self hδ)
    hs (hv.smooth_root 1) (hv.smooth_shift hn) hc fun q hq => (root_pos (hv.lorentz q hq)).ne'
  exact ⟨T, e, ht, fun q hq => ⟨hn q (hd q hq).1, (hd q hq).2⟩⟩

/-- The null time chart has no `A ≠ 0` condition, by choosing the sign of the root. -/
theorem Solves.null_chart (he : m.Solves k U) (h : m.RegularOn U) (hp : p ∈ U) :
    ∃ ε : ℝ, ∃ T e, ε ^ 2 = 1 ∧ IsTimeChart T e p U ∧ ∀ q ∈ e.source,
      m.root ε q + m.X q ≠ 0 ∧ HasFDerivAt T (form (m.root ε q) (m.nullShift ε q)) q := by
  obtain ⟨ε, hε, hu⟩ := exists_sign (h.lorentz p hp)
  have hc := ((h.smooth_root ε).add h.x).contDiffAt (h.isOpen.mem_nhds hp)
  obtain ⟨δ, hδ, hs, hn⟩ := h.small_ball hp hc.continuousAt hu
  have hv := h.restrict isOpen_ball (convex_ball p δ) (mem_ball_self hδ) hs
  have hcl (q : Plane) (hq : q ∈ ball p δ) :=
    (he.constraints h (hs hq)).null_closed (hv.smooth hq) (hv.lorentz q hq) hε (hn q hq)
  obtain ⟨T, e, ht, hd⟩ := chart_of_closed isOpen_ball (convex_ball p δ) (mem_ball_self hδ)
    hs (hv.smooth_root ε) (hv.smooth_null ε hn) hcl fun q hq => root_ne (hv.lorentz q hq) hε
  exact ⟨ε, T, e, hε, ht, fun q hq => ⟨hn q (hd q hq).1, (hd q hq).2⟩⟩

end Areal
end SeedCore.V5.B4Birk
