import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Macierz pojedynczego modu w kolejności (potencjał, pole elektryczne).
Na granicy zmiana bazy odwraca kolejność wektorów i skaluje pierwszy.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open Matrix Polynomial

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- Blok Stranga–Yee. Parametr μ jest kwadratem częstości. -/
def modalMatrix (dt μ : ℝ) : Mat₂ :=
  !![1 - dt ^ 2 * μ / 2, -dt * (1 - dt ^ 2 * μ / 4);
     dt * μ, 1 - dt ^ 2 * μ / 2]

theorem modal_det (dt μ : ℝ) : (modalMatrix dt μ).det = 1 := by
  simp [modalMatrix, det_fin_two]
  ring

theorem modal_trace (dt μ : ℝ) : (modalMatrix dt μ).trace = 2 - dt ^ 2 * μ := by
  simp [trace, Fin.sum_univ_two, modalMatrix]
  ring

theorem modal_charpoly (dt μ : ℝ) :
    (modalMatrix dt μ).charpoly = X ^ 2 - C (2 - dt ^ 2 * μ) * X + 1 := by
  rw [charpoly_fin_two, modal_trace, modal_det, map_one]

theorem critical_nonzero {dt μ : ℝ} (h : dt ^ 2 * μ = 4) :
    dt ≠ 0 ∧ μ ≠ 0 ∧ dt * μ ≠ 0 := by
  have hd : dt ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  have hm : μ ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  exact ⟨hd, hm, mul_ne_zero hd hm⟩

theorem modal_critical {dt μ : ℝ} (h : dt ^ 2 * μ = 4) :
    modalMatrix dt μ = !![-1, 0; dt * μ, -1] := by
  unfold modalMatrix
  rw [h]
  norm_num

theorem critical_charpoly {dt μ : ℝ} (h : dt ^ 2 * μ = 4) :
    (modalMatrix dt μ).charpoly = (X + 1) ^ 2 := by
  rw [modal_charpoly, h, show (2 : ℝ) - 4 = -2 by norm_num, map_neg, Polynomial.C_ofNat]
  ring

/-- Standardowy blok Jordana z jedynką nad przekątną. -/
def jordanNeg : Mat₂ := !![-1, 1; 0, -1]

def jordanChange (dt μ : ℝ) : Mat₂ := !![0, 1; dt * μ, 0]

theorem jordanChange_det (dt μ : ℝ) :
    (jordanChange dt μ).det = -(dt * μ) := by
  simp [jordanChange, det_fin_two]

theorem jordan_similar {dt μ : ℝ} (h : dt ^ 2 * μ = 4) :
    IsUnit (jordanChange dt μ) ∧
    modalMatrix dt μ * jordanChange dt μ = jordanChange dt μ * jordanNeg := by
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, jordanChange_det, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr (critical_nonzero h).2.2
  · rw [modal_critical h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jordanChange, jordanNeg]

theorem critical_nilpotent {dt μ : ℝ} (h : dt ^ 2 * μ = 4) :
    modalMatrix dt μ + 1 ≠ 0 ∧ (modalMatrix dt μ + 1) ^ 2 = 0 := by
  rw [modal_critical h]
  constructor
  · intro h0
    have hc := congrArg (fun A : Mat₂ => A 1 0) h0
    exact (critical_nonzero h).2.2 (by simpa using hc)
  · rw [sq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

/-- Potęga dla każdej liczby kroków, łącznie z zerem. -/
theorem critical_power {dt μ : ℝ} (h : dt ^ 2 * μ = 4) (k : ℕ) :
    modalMatrix dt μ ^ k = (-1 : ℝ) ^ k • !![1, 0; -(k : ℝ) * (dt * μ), 1] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, modal_critical h, pow_succ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

/-- Rozkład wielomianu charakterystycznego na czynniki odpowiadające blokom. -/
theorem charpoly_blocks {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Mat₂) :
    (blockDiagonal A).charpoly = ∏ i, (A i).charpoly := by
  have h : (blockDiagonal A).charmatrix = blockDiagonal (fun i => (A i).charmatrix) := by
    ext ⟨a, i⟩ ⟨b, j⟩ : 2
    by_cases hij : i = j
    · subst j
      simp [charmatrix_apply, diagonal_apply]
    · simp [blockDiagonal_apply', hij]
  rw [charpoly, h, det_blockDiagonal]
  rfl

theorem mulVec_blocks {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → Mat₂) (v : Fin 2 × ι → ℝ) (a : Fin 2) (i : ι) :
    (blockDiagonal A *ᵥ v) (a, i) = (A i *ᵥ fun b => v (b, i)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply', ite_mul]

end SeedCore.V5.B5CFL
