import SeedCore.V5.Rellich.B7RelImplicit
import SeedCore.V5.Rellich.B7RelBranch

/-!
# Restriction of the analytic chart to real Hermitian curves

All neighborhood hypotheses are local at an arbitrary real parameter `a`.
The regularity order is preserved. In particular `1` and `ω` give the
continuously differentiable and real analytic forms.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter Module

namespace SeedCore.V5.B7Rel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
variable {H : ℝ → E →L[ℂ] E} {a e₀ : ℝ} {u r : E} {n : ℕ∞ω}

/-- On the Hermitian curve the complex eigenvalue returned by the implicit
function theorem is real. This fact justifies taking the real part below. -/
theorem IsEigenchart.realBranch {g : (E →L[ℂ] E) → ℂ × E}
    (h : IsEigenchart (H a) e₀ u r g)
    (hH : ContDiffAt ℝ n H a) (hHerm : ∀ᶠ s in 𝓝 a, (H s).toLinearMap.IsSymmetric) :
    IsBranch n (fun s => (H s).toLinearMap) a e₀ u r
      (fun s => (g (H s)).1.re) (fun s => (g (H s)).2) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hc : ContDiffAt ℂ n g (H a) := h.analytic.contDiffAt
  have hreg : ContDiffAt ℝ n (g ∘ H) a := (hc.restrict_scalars ℝ).comp a hH
  have heq : ∀ᶠ s in 𝓝 a, ⟪r, (g (H s)).2⟫_ℂ = 1 ∧
      H s (g (H s)).2 = (g (H s)).1 • (g (H s)).2 :=
    (hH.continuousAt.tendsto.eventually h.equation).mono fun s hs =>
      (eigenSystem_eq r (H s) (g (H s)).1 (g (H s)).2).mp hs
  have hre : ∀ᶠ s in 𝓝 a, ((g (H s)).1.re : ℂ) = (g (H s)).1 := by
    filter_upwards [hHerm, heq] with s hsym hsol
    exact eigenvalue_real hsym (ne_zero_of_overlap hsol.1) hsol.2
  refine ⟨by simp only [h.center, Complex.ofReal_re], by simp only [h.center],
    Complex.reCLM.contDiff.contDiffAt.comp a hreg.fst, hreg.snd, ?_,
    heq.mono fun _ hs => hs.1, ?_⟩
  · filter_upwards [heq, hre] with s hsol hreal
    change H s (g (H s)).2 = ((g (H s)).1.re : ℂ) • (g (H s)).2
    rw [hreal]
    exact hsol.2
  · have ht : Tendsto (fun p : ℝ × ℂ => (H p.1, p.2)) (𝓝 (a, (e₀ : ℂ)))
        (𝓝 (H a, (e₀ : ℂ))) :=
      hH.continuousAt.tendsto.prodMap_nhds tendsto_id
    filter_upwards [ht.eventually h.isolated, (continuous_fst.tendsto (a, (e₀ : ℂ))).eventually hre]
      with p hp hreal
    intro w hw he
    obtain ⟨hz, hv⟩ := hp w hw he
    exact ⟨hz.trans hreal.symm, hv⟩

/-- Operator version with arbitrary fixed reference `r` with unit overlap. -/
theorem rellich_operator (hH : ContDiffAt ℝ n H a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).toLinearMap.IsSymmetric)
    (hu : ⟪r, u⟫_ℂ = 1) (he : H a u = (e₀ : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace (H a).toLinearMap (e₀ : ℂ)) = 1) :
    ∃ e v, IsBranch n (fun s => (H s).toLinearMap) a e₀ u r e v := by
  obtain ⟨g, hg⟩ := analytic_eigenchart hHerm.self_of_nhds hu he hs
  exact ⟨_, _, hg.realBranch hH hHerm⟩

end SeedCore.V5.B7Rel
