import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases

/-!
# Grupy macierzowe w podwójnym pokryciu czterowymiarowym

Czynniki działają na kolumnach. Element oznaczony przez `minusOne`
to para dwóch ujemnych macierzy jednostkowych.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

abbrev SU2 : Type := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
abbrev Spin4 : Type := SU2 × SU2
abbrev SO4 : Type := ↥(Matrix.specialOrthogonalGroup (Fin 4) ℝ)

/-- Macierz −I w pełnej SU(2). -/
def negId : SU2 :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    simp [Matrix.det_neg]⟩

@[simp] theorem negId_val : negId.val = -1 := rfl

theorem negId_ne_one : negId ≠ 1 := by
  intro h
  have he := congrArg (fun A : SU2 => A.val 0 0) h
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 at he
  norm_num at he

@[simp] theorem negId_mul_self : negId * negId = 1 := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1
  simp

theorem negId_comm (U : SU2) : negId * U = U * negId := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * U.val = U.val * -1
  simp

/-- Nieidentycznościowy element diagonalnej podgrupy centralnej. -/
def minusOne : Spin4 := (negId, negId)

theorem minusOne_ne_one : minusOne ≠ 1 :=
  fun h => negId_ne_one (congrArg Prod.fst h)

@[simp] theorem minusOne_mul_self : minusOne * minusOne = 1 :=
  Prod.ext negId_mul_self negId_mul_self

theorem minusOne_comm (g : Spin4) : minusOne * g = g * minusOne :=
  Prod.ext (negId_comm g.1) (negId_comm g.2)

end SeedCore.V5.B6Cover
