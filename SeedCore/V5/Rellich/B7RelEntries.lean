import SeedCore.V5.Rellich.B7RelMatrix

/-!
# Entrywise statement at zero

This version spells out the hypotheses and conclusions directly, including
the open interval, the spectral disc and uniqueness of a local solution.
Both the smoothness hypothesis and the derivative use only individual entries.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix.Norms.Elementwise
open Filter

namespace SeedCore.V5.B7Rel

variable {ι : Type*} [Fintype ι] {H : ℝ → Matrix ι ι ℂ}

theorem matrix_deriv_entries {a : ℝ} (hd : DifferentiableAt ℝ H a) :
    deriv H a = Matrix.of (fun i j => deriv (fun s => H s i j) a) := by
  apply Matrix.ext
  intro i j
  exact ((matrix_hasDerivAt_iff.mp hd.hasDerivAt i j).deriv).symm

/-- Coordinate expansion in the convention conjugate-linear on the left. -/
theorem matrix_pairing [DecidableEq ι] (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℂ = ∑ i, star (u i) * (∑ j, A i j * v j) := by
  exact (EuclideanSpace.inner_eq_star_dotProduct u (A.toEuclideanLin v)).trans (dotProduct_comm _ _)

/-- B7.1 with the algebraic multiplicity hypothesis and the unit-norm correction.
The eigenvalue derivative is an equality in ℂ, with the real derivative on the left. -/
theorem rellich_at_zero [DecidableEq ι] {e₀ : ℝ} {u : EuclideanSpace ℂ ι}
    (hH : ∀ i j, ContDiffAt ℝ 1 (fun s => H s i j) 0)
    (hHerm : ∀ᶠ s in 𝓝 (0 : ℝ), (H s).IsHermitian)
    (hu : ‖u‖ = 1) (he : (H 0).toEuclideanLin u = (e₀ : ℂ) • u)
    (hs : (H 0).charpoly.rootMultiplicity (e₀ : ℂ) = 1) :
    ∃ (e : ℝ → ℝ) (v : ℝ → EuclideanSpace ℂ ι), e 0 = e₀ ∧ v 0 = u ∧
      (∃ ε > 0, ∃ δ > 0,
        ContDiffOn ℝ 1 e (Metric.ball 0 ε) ∧ ContDiffOn ℝ 1 v (Metric.ball 0 ε) ∧
        ∀ s ∈ Metric.ball 0 ε,
          dist (e s : ℂ) (e₀ : ℂ) < δ ∧
          (H s).toEuclideanLin (v s) = (e s : ℂ) • v s ∧ ⟪u, v s⟫_ℂ = 1 ∧
          Module.finrank ℂ (Module.End.eigenspace (H s).toEuclideanLin (e s : ℂ)) = 1 ∧
          ∃! q : ℂ × EuclideanSpace ℂ ι, dist q.1 (e₀ : ℂ) < δ ∧
            (H s).toEuclideanLin q.2 = q.1 • q.2 ∧ ⟪u, q.2⟫_ℂ = 1) ∧
      (∀ (f : ℝ → ℝ) (w : ℝ → EuclideanSpace ℂ ι), ContinuousAt f 0 → f 0 = e₀ →
        (∀ᶠ s in 𝓝 0, (H s).toEuclideanLin (w s) = (f s : ℂ) • w s) →
        (∀ᶠ s in 𝓝 0, ⟪u, w s⟫_ℂ = 1) → f =ᶠ[𝓝 0] e ∧ w =ᶠ[𝓝 0] v) ∧
      (∀ᶠ s in 𝓝 0, (H s).charpoly.rootMultiplicity (e s : ℂ) = 1) ∧
      HasDerivAt e ((⟪u, (Matrix.of (fun i j => deriv (fun s => H s i j) 0)).toEuclideanLin u⟫_ℂ).re) 0 ∧
      ((deriv e 0 : ℝ) : ℂ) =
        ⟪u, (Matrix.of (fun i j => deriv (fun s => H s i j) 0)).toEuclideanLin u⟫_ℂ := by
  have hc : ContDiffAt ℝ 1 H 0 := matrix_contDiffAt_iff.mpr hH
  obtain ⟨e, v, hb, hm, hd, hf⟩ := rellich_matrix_root one_ne_zero hc hHerm hu he hs
  rw [matrix_deriv_entries (hc.differentiableAt one_ne_zero)] at hd hf
  exact ⟨e, v, hb.value, hb.vector, hb.on_ball (by simp),
    fun _ _ h₁ h₂ h₃ h₄ => hb.unique h₁ h₂ h₃ h₄, hm, hd, hf⟩

end SeedCore.V5.B7Rel
