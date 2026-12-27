import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Simple eigenvalues in a complex inner product space

The multiplicity used below is the dimension of the eigenspace. For a Hermitian
operator it also equals the root multiplicity in the characteristic polynomial.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open Module

namespace SeedCore.V5.B7Rel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : E →ₗ[ℂ] E} {z : ℂ} {u : E}

/-- The one-dimensional eigenspace criterion in terms of any chosen eigenvector. -/
theorem simple_iff_spans (hu : u ≠ 0) (he : A u = z • u) :
    finrank ℂ (End.eigenspace A z) = 1 ↔ ∀ w, A w = z • w → ∃ c : ℂ, c • u = w := by
  have hm : u ∈ End.eigenspace A z := End.mem_eigenspace_iff.mpr he
  constructor
  · intro h w hw
    have hw' : w ∈ End.eigenspace A z := End.mem_eigenspace_iff.mpr hw
    rw [eq_span_singleton_of_mem_of_finrank_eq_one h hm hu] at hw'
    exact Submodule.mem_span_singleton.mp hw'
  · intro h
    have hspan : End.eigenspace A z = Submodule.span ℂ {u} := by
      apply le_antisymm
      · intro w hw
        exact Submodule.mem_span_singleton.mpr (h w (End.mem_eigenspace_iff.mp hw))
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)
    rw [hspan, finrank_span_singleton hu]

/-- No distinction between geometric and algebraic multiplicity in this setting. -/
theorem multiplicity_eq_finrank [FiniteDimensional ℂ E] (hA : A.IsSymmetric) (μ : ℂ) :
    A.charpoly.rootMultiplicity μ = finrank ℂ (End.eigenspace A μ) := by
  rw [← LinearMap.finrank_maxGenEigenspace_eq,
    hA.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]

theorem eigenvalue_real (hA : A.IsSymmetric) (hu : u ≠ 0) (he : A u = z • u) :
    (z.re : ℂ) = z :=
  Complex.conj_eq_iff_re.mp (hA.conj_eigenvalue_eq_self
    (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr he, hu⟩))

theorem inner_unit (hu : ‖u‖ = 1) : ⟪u, u⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, hu]

theorem ne_zero_of_overlap {w : E} (h : ⟪u, w⟫_ℂ = 1) : w ≠ 0 := by
  rintro rfl
  simp at h

/-- Pairing with the left eigenvector in the convention conjugate-linear on the left. -/
theorem inner_eigen_apply {e : ℝ} (hA : A.IsSymmetric) (he : A u = (e : ℂ) • u)
    (w : E) : ⟪u, A w⟫_ℂ = (e : ℂ) * ⟪u, w⟫_ℂ := by
  rw [← hA u w, he, inner_smul_left, Complex.conj_ofReal]

end SeedCore.V5.B7Rel
