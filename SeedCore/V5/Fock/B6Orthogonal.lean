import SeedCore.V5.Fock.B6Zone

/-!
Schur orthogonality within one shell. The same number 2π²/(k+1)
occurs both as the eigenvalue and as the squared norm of each entry.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin


variable {k : ℕ}

def averageRow (A : Spin k) (u : S) := weight k u * A * (weight k u)ᴴ

theorem average_int (A : Spin k) : SummableEntries (averageRow A) := by
  intro i j
  apply scalar_integrable
  have hc : Continuous (averageRow A) :=
    ((weight_cont k).mul continuous_const).mul (weight_cont k).matrix_conjTranspose
  exact (continuous_apply j).comp ((continuous_apply i).comp hc)

theorem average_scalar (A : Spin k) :
    ∃ c : ℂ, mean (averageRow A) = c • (1 : Spin k) := by
  apply scalar_of_commutes
  intro g
  have he := (mean_move g 1 (averageRow A)).symm
  have hh (u) : averageRow A (move g 1 u) =
      rho k g * averageRow A u * (rho k g)ᴴ := by
    simp only [averageRow, weight_move, rho_one,conjTranspose_one,mul_one,
      conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [hh] at he
  rw [mean_sandwich (average_int A)] at he
  calc
    _ = rho k g * mean (averageRow A) * (rho k g)ᴴ * rho k g := congrArg (· * rho k g) he
    _ = _ := by rw [Matrix.mul_assoc,rho_unitary,mul_one]

theorem average (A : Spin k) :
    mean (averageRow A) = (value k * trace A : ℂ) • (1 : Spin k) := by
  obtain ⟨c,hc⟩ := average_scalar A
  have ht := mean_trace (average_int A)
  have he (u) : trace (averageRow A u) = trace A := by
    rw [averageRow,Matrix.trace_mul_cycle,weight,rho_unitary,one_mul]
  simp_rw [he] at ht
  rw [hc,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,integral_const_c] at ht
  have hn : (dim k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dim_pos k).ne'
  have hf : c = (value k * trace A : ℂ) := by
    rw [value,Complex.ofReal_div,div_mul_eq_mul_div,eq_div_iff hn]
    simpa [dim] using ht
  rw [hc,hf]

theorem entry_orthogonal (k : ℕ) (i j p q : Fin (k+1)) :
    (∫ u, weight k u i j * conj (weight k u p q) ∂surface) =
      if i = p ∧ j = q then (value k : ℂ) else 0 := by
  have he := congrArg (fun A : Spin k => A i p) (average (Matrix.single j q 1))
  have hi (u) : averageRow (Matrix.single j q 1) u i p =
      weight k u i j * conj (weight k u p q) := by
    simp [averageRow,Matrix.mul_apply,Matrix.single_apply,ite_and]
  simp only [mean,Matrix.of_apply,hi] at he
  rw [he]
  by_cases h : j = q
  · subst q
    simp [Matrix.smul_apply,Matrix.one_apply]
  simp [h]

theorem conjugate_orthogonal (k : ℕ) (i j p q : Fin (k+1)) :
    (∫ u, conj (weight k u i j) * weight k u p q ∂surface) =
      if i = p ∧ j = q then (value k : ℂ) else 0 := by
  simp_rw [mul_comm (conj _) _,entry_orthogonal]
  simp only [eq_comm (a := p) (b := i),eq_comm (a := q) (b := j)]

end SeedCore.V5.B6Sphere
