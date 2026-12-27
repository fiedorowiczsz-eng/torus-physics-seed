import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Static spherical metrics in a radial chart.  The area radius R need not be the
radial coordinate.  σ denotes sin θ on the positively oriented polar patch.
The operation on a two-form uses the determinant and the matrix inverse.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric

abbrev Ix := Fin 4
abbrev Mat := Matrix Ix Ix ℝ

/-- Coordinate order t, radial coordinate, θ, φ. -/
def metric (A B R σ : ℝ) : Mat :=
  Matrix.diagonal ![-A, B, R ^ 2, R ^ 2 * σ ^ 2]

def volume (g : Mat) : ℝ := Real.sqrt (-g.det)

/-- The density of weight one with both indices raised. -/
def density (g F : Mat) : Mat :=
  Matrix.of fun i j => volume g *
    ∑ a : Ix, ∑ b : Ix, g⁻¹ i a * g⁻¹ j b * F a b

def Skew (F : Mat) : Prop := ∀ i j, F i j = -F j i

theorem Skew.diag {F : Mat} (h : Skew F) (i : Ix) : F i i = 0 := by
  exact CharZero.eq_neg_self_iff.mp (h i i)

theorem metric_det (A B R σ : ℝ) :
    (metric A B R σ).det = -(A * B * R ^ 4 * σ ^ 2) := by
  rw [metric, Matrix.det_diagonal, Fin.prod_univ_four]
  change -A * B * R ^ 2 * (R ^ 2 * σ ^ 2) = _
  ring

theorem metric_volume {A B R σ : ℝ} (hA : 0 < A) (hB : 0 < B) (hσ : 0 < σ) :
    volume (metric A B R σ) = Real.sqrt A * Real.sqrt B * R ^ 2 * σ := by
  unfold volume
  rw [metric_det, neg_neg, ← Real.sqrt_sq (show 0 ≤ Real.sqrt A * Real.sqrt B * R ^ 2 * σ
    by positivity)]
  congr 1
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  ring

def inverseEntries (A B R σ : ℝ) : Ix → ℝ :=
  ![-A⁻¹, B⁻¹, (R ^ 2)⁻¹, (R ^ 2 * σ ^ 2)⁻¹]

theorem metric_mul_inv {A B R σ : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hR : R ≠ 0) (hσ : σ ≠ 0) :
    metric A B R σ * Matrix.diagonal (inverseEntries A B R σ) = 1 := by
  rw [metric, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · change -A * -A⁻¹ = 1
    rw [neg_mul_neg, mul_inv_cancel₀ hA]
  · exact mul_inv_cancel₀ hB
  · exact mul_inv_cancel₀ (pow_ne_zero 2 hR)
  · exact mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 2 hσ))

theorem metric_inv {A B R σ : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hR : R ≠ 0) (hσ : σ ≠ 0) :
    (metric A B R σ)⁻¹ = Matrix.diagonal (inverseEntries A B R σ) :=
  Matrix.inv_eq_right_inv (metric_mul_inv hA hB hR hσ)

theorem density_apply {A B R σ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hR : 0 < R) (hσ : 0 < σ) (F : Mat) (i j : Ix) :
    density (metric A B R σ) F i j =
      Real.sqrt A * Real.sqrt B * R ^ 2 * σ *
        (inverseEntries A B R σ i * inverseEntries A B R σ j * F i j) := by
  unfold density
  rw [Matrix.of_apply, metric_volume hA hB hσ, metric_inv hA.ne' hB.ne' hR.ne' hσ.ne']
  simp [Matrix.diagonal_apply, ite_mul, mul_ite]

private theorem contract_skew (c : ℝ) (L : Mat) {F : Mat} (h : Skew F) (i j : Ix) :
    c * (∑ a : Ix, ∑ b : Ix, L i a * L j b * F a b) =
      -(c * ∑ a : Ix, ∑ b : Ix, L j a * L i b * F a b) := by
  rw [← mul_neg]
  refine congrArg (c * ·) ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h a b, mul_comm (L i a) (L j b), mul_neg]

theorem density_skew (g : Mat) {F : Mat} (h : Skew F) : Skew (density g F) :=
  contract_skew (volume g) g⁻¹ h

end SeedCore.V5.B4Metric
