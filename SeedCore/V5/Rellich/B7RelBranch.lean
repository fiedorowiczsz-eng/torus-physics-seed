import SeedCore.V5.Rellich.B7RelSpectral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local real eigenbranches

`u` is the initial eigenvector, `r` the fixed reference for the overlap.
For a unit initial vector the reference in the main theorem is exactly `u`.
The last field asserts isolation in a product neighborhood of (parameter, eigenvalue).
It imposes no neighborhood condition on the competing eigenvector.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter Module

namespace SeedCore.V5.B7Rel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]

/-- A real eigenvalue and a vector in a fixed complex gauge. -/
structure IsBranch (n : ℕ∞ω) (H : ℝ → E →ₗ[ℂ] E) (a e₀ : ℝ) (u r : E)
    (e : ℝ → ℝ) (v : ℝ → E) : Prop where
  value : e a = e₀
  vector : v a = u
  value_reg : ContDiffAt ℝ n e a
  vector_reg : ContDiffAt ℝ n v a
  eigen : ∀ᶠ s in 𝓝 a, H s (v s) = (e s : ℂ) • v s
  overlap : ∀ᶠ s in 𝓝 a, ⟪r, v s⟫_ℂ = 1
  isolated : ∀ᶠ p in 𝓝 (a, (e₀ : ℂ)), ∀ w : E, w ≠ 0 → H p.1 w = p.2 • w →
    p.2 = (e p.1 : ℂ) ∧ w = ⟪r, w⟫_ℂ • v p.1

namespace IsBranch

variable {n : ℕ∞ω} {H : ℝ → E →ₗ[ℂ] E} {a e₀ : ℝ} {u r : E}
variable {e : ℝ → ℝ} {v : ℝ → E} (h : IsBranch n H a e₀ u r e v)

include h

theorem nonzero : ∀ᶠ s in 𝓝 a, v s ≠ 0 :=
  h.overlap.mono fun _ hs => ne_zero_of_overlap hs

/-- A uniform disc in the spectral plane valid on an interval of parameters. -/
theorem isolation_radius :
    ∃ δ > 0, ∀ s : ℝ, dist s a < δ → ∀ z : ℂ, dist z (e₀ : ℂ) < δ →
      ∀ w : E, w ≠ 0 → H s w = z • w → z = (e s : ℂ) ∧ w = ⟪r, w⟫_ℂ • v s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h.isolated
  exact ⟨δ, hδ, fun s hs z hz => hball (y := (s, z)) (max_lt hs hz)⟩

/-- Simplicity persists along the constructed branch. -/
theorem simple :
    ∀ᶠ s in 𝓝 a, finrank ℂ (End.eigenspace (H s) (e s : ℂ)) = 1 := by
  have hc : Tendsto (fun s => (e s : ℂ)) (𝓝 a) (𝓝 (e₀ : ℂ)) := by
    rw [← h.value]
    exact (Complex.continuous_ofReal.continuousAt.comp h.value_reg.continuousAt).tendsto
  filter_upwards [h.eigen, h.nonzero, (tendsto_id.prodMk_nhds hc).eventually h.isolated]
    with s hs hv hsep
  apply (simple_iff_spans hv hs).mpr
  intro w hw
  by_cases hw0 : w = 0
  · exact ⟨0, by rw [zero_smul, hw0]⟩
  · exact ⟨⟪r, w⟫_ℂ, (hsep w hw0 hw).2.symm⟩

/-- Uniqueness as a germ. Only convergence of the competing eigenvalue is needed. -/
theorem unique_complex {z : ℝ → ℂ} {w : ℝ → E}
    (hz : Tendsto z (𝓝 a) (𝓝 (e₀ : ℂ)))
    (hw : ∀ᶠ s in 𝓝 a, H s (w s) = z s • w s) (hr : ∀ᶠ s in 𝓝 a, ⟪r, w s⟫_ℂ = 1) :
    z =ᶠ[𝓝 a] (fun s => (e s : ℂ)) ∧ w =ᶠ[𝓝 a] v := by
  have heq : ∀ᶠ s in 𝓝 a, z s = (e s : ℂ) ∧ w s = v s := by
    filter_upwards [hw, hr, (tendsto_id.prodMk_nhds hz).eventually h.isolated] with s h₁ h₂ h₃
    obtain ⟨he, hv⟩ := h₃ (w s) (ne_zero_of_overlap h₂) h₁
    exact ⟨he, by simpa only [h₂, one_smul, id_eq] using hv⟩
  exact ⟨heq.mono fun _ hs => hs.1, heq.mono fun _ hs => hs.2⟩

theorem unique {f : ℝ → ℝ} {w : ℝ → E} (hf : ContinuousAt f a) (hf₀ : f a = e₀)
    (hw : ∀ᶠ s in 𝓝 a, H s (w s) = (f s : ℂ) • w s)
    (hr : ∀ᶠ s in 𝓝 a, ⟪r, w s⟫_ℂ = 1) :
    f =ᶠ[𝓝 a] e ∧ w =ᶠ[𝓝 a] v := by
  have hz : Tendsto (fun s => (f s : ℂ)) (𝓝 a) (𝓝 (e₀ : ℂ)) := by
    rw [← hf₀]
    exact (Complex.continuous_ofReal.continuousAt.comp hf).tendsto
  obtain ⟨h₁, h₂⟩ := h.unique_complex hz hw hr
  exact ⟨h₁.mono fun _ hs => Complex.ofReal_injective hs, h₂⟩

/-- Both functions have the asserted regularity on a common neighborhood for finite
orders and for the analytic order. -/
theorem regular_near (hn : n ≠ ∞) :
    ∀ᶠ s in 𝓝 a, ContDiffAt ℝ n e s ∧ ContDiffAt ℝ n v s :=
  (h.value_reg.eventually hn).and (h.vector_reg.eventually hn)

end IsBranch
end SeedCore.V5.B7Rel
