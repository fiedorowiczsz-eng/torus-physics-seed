import SeedCore.V5.Rellich.B7RelSpectral
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Matrix coordinates for the Rellich theorem

The elementwise norm makes regularity and derivatives definitionally the same
as for a two-index array. The operator action uses the Hilbert norm on vectors.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Matrix.Norms.Elementwise
open Module

namespace SeedCore.V5.B7Rel

variable {ι : Type*} [Fintype ι]
variable {H : ℝ → Matrix ι ι ℂ} {a : ℝ} {n : ℕ∞ω}

theorem matrix_contDiffAt_iff :
    ContDiffAt ℝ n H a ↔ ∀ i j, ContDiffAt ℝ n (fun s => H s i j) a := by
  change ContDiffAt ℝ n (fun s i j => H s i j) a ↔ _
  exact contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

theorem matrix_hasDerivAt_iff {K : Matrix ι ι ℂ} :
    HasDerivAt H K a ↔ ∀ i j, HasDerivAt (fun s => H s i j) (K i j) a := by
  change HasDerivAt (fun s i j => H s i j) (fun i j => K i j) a ↔ _
  exact hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)

variable [DecidableEq ι]

/-- Passing from matrices to operators is continuous real-linear. -/
def matrixOperator :
    Matrix ι ι ℂ →L[ℝ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
  (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := ι)).trans
    LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap).restrictScalars ℝ

theorem matrixOperator_toLinearMap (A : Matrix ι ι ℂ) :
    (matrixOperator A).toLinearMap = A.toEuclideanLin := rfl

theorem matrixOperator_apply (A : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    matrixOperator A u = A.toEuclideanLin u := rfl

/-- Differentiate the family at a fixed state. -/
theorem hasDerivAt_matrix_action {K : Matrix ι ι ℂ} (h : HasDerivAt H K a)
    (u : EuclideanSpace ℂ ι) :
    HasDerivAt (fun s => (H s).toEuclideanLin u) (K.toEuclideanLin u) a :=
  (((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) u).restrictScalars ℝ).comp
    matrixOperator).hasFDerivAt.comp_hasDerivAt a h

/-- Equivalence with multiplicity of the actual matrix characteristic polynomial. -/
theorem matrix_multiplicity_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (z : ℂ) :
    A.charpoly.rootMultiplicity z = finrank ℂ (End.eigenspace A.toEuclideanLin z) := by
  rw [← multiplicity_eq_finrank (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]

end SeedCore.V5.B7Rel
