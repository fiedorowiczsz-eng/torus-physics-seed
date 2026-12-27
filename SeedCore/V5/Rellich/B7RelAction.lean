import SeedCore.V5.Rellich.B7RelCurve
import SeedCore.V5.Rellich.B7RelHF

/-!
# An interface for operators specified by their action

In finite dimension regularity on fixed vectors is sufficient. This interface
also applies when operator entries are not convenient to compute explicitly.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter Module

namespace SeedCore.V5.B7Rel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
variable {H : ℝ → E →ₗ[ℂ] E} {a e₀ : ℝ} {u : E} {n : ℕ∞ω}

/-- Recover operator-norm regularity from the values on a finite basis. -/
theorem contDiffAt_of_actions (h : ∀ w, ContDiffAt ℝ n (fun s => H s w) a) :
    ContDiffAt ℝ n (fun s => (H s).toContinuousLinearMap) a := by
  let b := Module.finBasis ℂ E
  let L : (Fin (finrank ℂ E) → E) →L[ℝ] (E →L[ℂ] E) :=
    (((b.constr ℂ).trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
      ).restrictScalars ℝ
  have heq : (fun s => (H s).toContinuousLinearMap) = L ∘ (fun s i => H s (b i)) := by
    funext s
    exact congrArg LinearMap.toContinuousLinearMap (b.constr_self ℂ (H s)).symm
  rw [heq]
  exact L.contDiff.contDiffAt.comp a (contDiffAt_pi.mpr fun i => h (b i))

/-- Simple-eigenvalue theorem with regularity expressed on fixed input states. -/
theorem rellich_action (hn : n ≠ 0) (hH : ∀ w, ContDiffAt ℝ n (fun s => H s w) a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsSymmetric)
    (hu : ‖u‖ = 1) (he : H a u = (e₀ : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace (H a) (e₀ : ℂ)) = 1) :
    ∃ e v, IsBranch n H a e₀ u u e v ∧
      HasDerivAt e ((⟪u, deriv (fun s => H s u) a⟫_ℂ).re) a ∧
      ((deriv e a : ℝ) : ℂ) = ⟪u, deriv (fun s => H s u) a⟫_ℂ := by
  obtain ⟨e, v, hb⟩ := rellich_operator (contDiffAt_of_actions hH) hHerm (inner_unit hu) he hs
  exact ⟨e, v, hb, hb.hellmann_feynman hn hHerm hu ((hH u).differentiableAt hn).hasDerivAt⟩

/-- The spanning formulation of simplicity avoids assembling a matrix or a characteristic
polynomial. The regularity of the eigenpair is a conclusion. -/
theorem rellich_action_C1 (hH : ∀ w, ContDiffAt ℝ 1 (fun s => H s w) a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsSymmetric)
    (hu : ‖u‖ = 1) (he : H a u = (e₀ : ℂ) • u)
    (hs : ∀ w, H a w = (e₀ : ℂ) • w → ∃ c : ℂ, c • u = w) :
    ∃ e v, IsBranch 1 H a e₀ u u e v ∧
      HasDerivAt e ((⟪u, deriv (fun s => H s u) a⟫_ℂ).re) a ∧
      ((deriv e a : ℝ) : ℂ) = ⟪u, deriv (fun s => H s u) a⟫_ℂ :=
  rellich_action one_ne_zero hH hHerm hu he
    ((simple_iff_spans (ne_zero_of_overlap (inner_unit hu)) he).mpr hs)

end SeedCore.V5.B7Rel
