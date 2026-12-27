import SeedCore.V5.Hydrogen.B6SpinPower
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Eksponenta macierzowa rzeczywistej algebry su(2) -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix NormedSpace SeedCore.L5_SO4Spin

/-- Macierz formy naprzemiennej na spinorach. -/
def area : Spin 1 := !![0, 1; -1, 0]

theorem area_det (M : Spin 1) : Mᵀ * area * M = M.det • area := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [spin_one_mul, area, det_fin_two, Matrix.smul_apply] <;> ring

/-- Warunek zerowego śladu jest warunkiem infinitesymalnej niezmienniczości formy. -/
theorem area_semiconj (X : su2) : SemiconjBy area X.val (-X.valᵀ) := by
  change area * X.val = -X.valᵀ * area
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [spin_one_mul, area, su2_diagonal]

/-- W wymiarze dwa zachowanie formy naprzemiennej daje wyznacznik jeden. -/
theorem suExp_det (X : su2) : (exp X.val).det = 1 := by
  have h : exp (-(-X.valᵀ)) * area * exp X.val = area := by
    open scoped Matrix.Norms.Operator in
      exact (area_semiconj X).exp_neg_mul_mul_exp_eq_self
  rw [neg_neg, Matrix.exp_transpose, area_det] at h
  have h₀₁ := congrArg (fun M : Spin 1 => M 0 1) h
  change (exp X.val).det * 1 = 1 at h₀₁
  exact (mul_one _).symm.trans h₀₁

theorem suExp_unitary (X : su2) : exp X.val ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    show X.valᴴ = -X.val from X.property.1,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl X.val).neg_left, neg_add_cancel, exp_zero]

/-- Eksponenta obejmuje pełną algebrę z L5_SO4Spin. -/
def suExp (X : su2) : SU2 :=
  ⟨exp X.val, mem_specialUnitaryGroup_iff.mpr
    ⟨suExp_unitary X, suExp_det X⟩⟩

theorem suExp_val (X : su2) : (suExp X).val = exp X.val := rfl

theorem suExp_zero : suExp 0 = 1 := by
  apply Subtype.ext
  change exp (0 : Spin 1) = 1
  exact exp_zero

/-- Eksponenta iloczynu dwóch grup. -/
def pairExp (p : su2 × su2) : SU2 × SU2 := (suExp p.1, suExp p.2)

end SeedCore.V5.B6Spin
end
