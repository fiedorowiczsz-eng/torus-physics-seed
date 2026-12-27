import SeedCore.V5.Rellich.B7RelMatrixBase
import SeedCore.V5.Rellich.B7RelNeighborhood
import SeedCore.V5.Rellich.B7RelHF
import SeedCore.V5.Rellich.B7RelCurve

/-!
# Rellich and Hellmann–Feynman for finite Hermitian matrices

Use `rellich_matrix_C1` for the basic result. The implicit family is defined
near any real `a`, in particular `a = 0`. Its phase and scale are both fixed
by the complex overlap. Its norm may change away from the centre.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix.Norms.Elementwise
open Filter Module

namespace SeedCore.V5.B7Rel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → Matrix ι ι ℂ} {a e₀ : ℝ} {u r : EuclideanSpace ℂ ι} {n : ℕ∞ω}

/-- Fixed-reference version. It includes the case of a general nonzero initial state. -/
theorem rellich_matrix_ref (hH : ContDiffAt ℝ n H a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsHermitian)
    (hu : ⟪r, u⟫_ℂ = 1) (he : (H a).toEuclideanLin u = (e₀ : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace (H a).toEuclideanLin (e₀ : ℂ)) = 1) :
    ∃ e v, IsBranch n (fun s => (H s).toEuclideanLin) a e₀ u r e v := by
  have hc : ContDiffAt ℝ n (fun s => matrixOperator (H s)) a :=
    (matrixOperator (ι := ι)).contDiff.contDiffAt.comp a hH
  exact rellich_operator hc
    (hHerm.mono fun _ h => Matrix.isSymmetric_toEuclideanLin_iff.mpr h) hu he hs

/-- All positive orders of differentiability, including the analytic order. -/
theorem rellich_matrix (hn : n ≠ 0) (hH : ContDiffAt ℝ n H a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsHermitian)
    (hu : ‖u‖ = 1) (he : (H a).toEuclideanLin u = (e₀ : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace (H a).toEuclideanLin (e₀ : ℂ)) = 1) :
    ∃ e v, IsBranch n (fun s => (H s).toEuclideanLin) a e₀ u u e v ∧
      HasDerivAt e ((⟪u, (deriv H a).toEuclideanLin u⟫_ℂ).re) a ∧
      ((deriv e a : ℝ) : ℂ) = ⟪u, (deriv H a).toEuclideanLin u⟫_ℂ := by
  obtain ⟨e, v, hb⟩ := rellich_matrix_ref hH hHerm (inner_unit hu) he hs
  exact ⟨e, v, hb, hb.hellmann_feynman hn
    (hHerm.mono fun _ h => Matrix.isSymmetric_toEuclideanLin_iff.mpr h) hu
    (hasDerivAt_matrix_action (hH.differentiableAt hn).hasDerivAt u)⟩

/-- C¹ Rellich theorem and both the real and complex Hellmann–Feynman formulas.
See `IsBranch.unique` and `IsBranch.isolation_radius` for the uniqueness statements. -/
theorem rellich_matrix_C1 (hH : ContDiffAt ℝ 1 H a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsHermitian)
    (hu : ‖u‖ = 1) (he : (H a).toEuclideanLin u = (e₀ : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace (H a).toEuclideanLin (e₀ : ℂ)) = 1) :
    ∃ e v, IsBranch 1 (fun s => (H s).toEuclideanLin) a e₀ u u e v ∧
      HasDerivAt e ((⟪u, (deriv H a).toEuclideanLin u⟫_ℂ).re) a ∧
      ((deriv e a : ℝ) : ℂ) = ⟪u, (deriv H a).toEuclideanLin u⟫_ℂ :=
  rellich_matrix one_ne_zero hH hHerm hu he hs

/-- Real analytic Rellich theorem at a simple eigenvalue. -/
theorem rellich_matrix_analytic (hH : AnalyticAt ℝ H a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsHermitian)
    (hu : ‖u‖ = 1) (he : (H a).toEuclideanLin u = (e₀ : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace (H a).toEuclideanLin (e₀ : ℂ)) = 1) :
    ∃ e v, IsBranch ω (fun s => (H s).toEuclideanLin) a e₀ u u e v ∧
      AnalyticAt ℝ e a ∧ AnalyticAt ℝ v a ∧
      HasDerivAt e ((⟪u, (deriv H a).toEuclideanLin u⟫_ℂ).re) a ∧
      ((deriv e a : ℝ) : ℂ) = ⟪u, (deriv H a).toEuclideanLin u⟫_ℂ := by
  obtain ⟨e, v, hb, hf⟩ := rellich_matrix (n := ω) (by simp) hH.contDiffAt hHerm hu he hs
  exact ⟨e, v, hb, hb.value_reg.analyticAt, hb.vector_reg.analyticAt, hf⟩

/-- Algebraic multiplicity one can be supplied directly, and persists locally. -/
theorem rellich_matrix_root (hn : n ≠ 0) (hH : ContDiffAt ℝ n H a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsHermitian)
    (hu : ‖u‖ = 1) (he : (H a).toEuclideanLin u = (e₀ : ℂ) • u)
    (hs : (H a).charpoly.rootMultiplicity (e₀ : ℂ) = 1) :
    ∃ e v, IsBranch n (fun s => (H s).toEuclideanLin) a e₀ u u e v ∧
      (∀ᶠ s in 𝓝 a, (H s).charpoly.rootMultiplicity (e s : ℂ) = 1) ∧
      HasDerivAt e ((⟪u, (deriv H a).toEuclideanLin u⟫_ℂ).re) a ∧
      ((deriv e a : ℝ) : ℂ) = ⟪u, (deriv H a).toEuclideanLin u⟫_ℂ := by
  rw [matrix_multiplicity_eq hHerm.self_of_nhds] at hs
  obtain ⟨e, v, hb, hf⟩ := rellich_matrix hn hH hHerm hu he hs
  refine ⟨e, v, hb, ?_, hf⟩
  filter_upwards [hHerm, hb.simple] with s hA hsimple
  exact (matrix_multiplicity_eq hA _).trans hsimple

end SeedCore.V5.B7Rel
