import SeedCore.V5.Rellich.B7RelBranch

/-!
# A common open interval and a uniform spectral disc

This gives the neighborhood form of the result, with an explicit unique
quantifier over complex eigenpairs at each nearby real parameter.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter Module

namespace SeedCore.V5.B7Rel.IsBranch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
variable {H : ℝ → E →ₗ[ℂ] E} {a e₀ : ℝ} {u r : E}
variable {e : ℝ → ℝ} {v : ℝ → E} {n : ℕ∞ω}

/-- On one open interval the branch is regular, its eigenvalue stays simple, and
in one fixed spectral disc there is exactly one eigenpair with the prescribed overlap. -/
theorem on_ball (h : IsBranch n H a e₀ u r e v) (hn : n ≠ ∞) :
    ∃ ε > 0, ∃ δ > 0,
    ContDiffOn ℝ n e (Metric.ball a ε) ∧ ContDiffOn ℝ n v (Metric.ball a ε) ∧
    ∀ s ∈ Metric.ball a ε,
      dist (e s : ℂ) (e₀ : ℂ) < δ ∧ H s (v s) = (e s : ℂ) • v s ∧ ⟪r, v s⟫_ℂ = 1 ∧
      finrank ℂ (End.eigenspace (H s) (e s : ℂ)) = 1 ∧
      ∃! q : ℂ × E, dist q.1 (e₀ : ℂ) < δ ∧ H s q.2 = q.1 • q.2 ∧ ⟪r, q.2⟫_ℂ = 1 := by
  obtain ⟨δ, hδ, hsep⟩ := h.isolation_radius
  have hc : Tendsto (fun s => (e s : ℂ)) (𝓝 a) (𝓝 (e₀ : ℂ)) := by
    rw [← h.value]
    exact (Complex.continuous_ofReal.continuousAt.comp h.value_reg.continuousAt).tendsto
  have h₁ : ∀ᶠ s in 𝓝 a, dist s a < δ := Metric.ball_mem_nhds a hδ
  have h₂ : ∀ᶠ s in 𝓝 a, dist (e s : ℂ) (e₀ : ℂ) < δ :=
    hc.eventually (Metric.ball_mem_nhds (e₀ : ℂ) hδ)
  have hall := (h.regular_near hn).and (h₁.and (h₂.and (h.eigen.and (h.overlap.and h.simple))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨ε, hε, δ, hδ, ?_, ?_, ?_⟩
  · exact fun s hs => (hball (y := s) hs).1.1.contDiffWithinAt
  · exact fun s hs => (hball (y := s) hs).1.2.contDiffWithinAt
  · intro s hs
    obtain ⟨_, hsδ, heδ, he, hv, hsimple⟩ := hball (y := s) hs
    refine ⟨heδ, he, hv, hsimple, ((e s : ℂ), v s), ⟨heδ, he, hv⟩, ?_⟩
    rintro ⟨z, w⟩ ⟨hz, hw, hr⟩
    obtain ⟨hz', hw'⟩ := hsep s hsδ z hz w (ne_zero_of_overlap hr) hw
    exact Prod.ext hz' (by simpa only [hr, one_smul] using hw')

/-- Real analyticity on an open neighborhood rather than only at a single point. -/
theorem analytic_near (h : IsBranch ω H a e₀ u r e v) :
    ∃ ε > 0, AnalyticOnNhd ℝ e (Metric.ball a ε) ∧ AnalyticOnNhd ℝ v (Metric.ball a ε) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h.regular_near (by simp))
  exact ⟨ε, hε, fun s hs => (hball (y := s) hs).1.analyticAt,
    fun s hs => (hball (y := s) hs).2.analyticAt⟩

end SeedCore.V5.B7Rel.IsBranch
