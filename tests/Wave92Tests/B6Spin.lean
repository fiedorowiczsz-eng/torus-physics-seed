import SeedCore.V5.Hydrogen.B6SpinCenter
import SeedCore.V5.Hydrogen.B6SpinStructure
import SeedCore.V5.Hydrogen.B6SpinLieBridge
import Mathlib.Tactic.LinearCombination

/-! # Niezależne kontrole współczynników, znaków i kolejności czynników -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore.L5_SO4Spin SeedCore.L5_SO4Shell NormedSpace
open Complex (I)
open scoped Kronecker

/-- Na wszystkich macierzach diagonalnych odczytujemy kolejność wag
bez użycia pochodnej ani lematu o generatorach. -/
theorem test_diagonal_weights (k : ℕ) (a b : ℂ) :
    symPower k (diagonal ![a,b]) =
      diagonal (fun r : Fin (k+1) => a ^ (k-r.val) * b ^ r.val) := by
  apply coherent_ext_matrix
  intro v
  rw [symPower_coherent]
  funext r
  simp [coherent, mulVec_diagonal, mul_pow]
  ring

/-- Jawna macierz spinu jeden dla dowolnej macierzy spinorowej.
Testuje normalizację √2 bez odwołania do reguł drabinkowych. -/
theorem test_spin_one_matrix (g : SU2) :
    (spinRep 2 g).val =
      !![g.val 0 0 ^ 2, (Real.sqrt 2 : ℂ) * g.val 0 0 * g.val 0 1, g.val 0 1 ^ 2;
         (Real.sqrt 2 : ℂ) * g.val 0 0 * g.val 1 0, g.val 0 0 * g.val 1 1 + g.val 0 1 * g.val 1 0,
           (Real.sqrt 2 : ℂ) * g.val 0 1 * g.val 1 1;
         g.val 1 0 ^ 2, (Real.sqrt 2 : ℂ) * g.val 1 0 * g.val 1 1, g.val 1 1 ^ 2] := by
  have hc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hv (u : Fin 2 → ℂ) :
      coherent 2 u = ![u 0 ^ 2, (Real.sqrt 2 : ℂ) * u 0 * u 1, u 1 ^ 2] := by
    funext j
    fin_cases j <;> norm_num [coherent, binomNorm, Nat.choose]
  apply coherent_ext_matrix
  intro v
  rw [spinRep_val, symPower_coherent, hv, hv]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  · linear_combination -(g.val 0 0 * g.val 0 1 * v 0 * v 1) * hc
  · ring
  · linear_combination -(g.val 1 0 * g.val 1 1 * v 0 * v 1) * hc

/-- Waga środkowa zmienia znak przy obrocie wymieniającym osie. -/
theorem test_turn_spin_one :
    (spinRep 2 quarterTurn).val = !![0,0,1; 0,-1,0; 1,0,0] := by
  rw [test_spin_one_matrix]
  simp [quarterTurn]

/-- Sprawdzenie wpisów przy różnych macierzach w lewej i prawej chiralności. -/
theorem test_pair_order :
    (pairRep 1 (quarterTurn, quarterPhase)).val (0,0) (1,0) = I ∧
    (pairRep 1 (quarterTurn, quarterPhase)).val (0,0) (0,1) = 0 := by
  rw [pairRep_val, spinRep_fundamental, spinRep_fundamental]
  simp [quarterTurn, quarterPhase]

/-- Dwa dodatnie poziomy rozróżniają działanie pojedynczego znaku. -/
theorem test_parity :
    pairRep 1 (centralNeg,1) ≠ 1 ∧ pairRep 2 (centralNeg,1) = 1 := by
  rw [Ne, sign_eq_one_iff 1 _ (pairRep_center_left 1),
    sign_eq_one_iff 2 _ (pairRep_center_left 2)]
  decide

/-- Punkt centralny osiągnięty przez macierzowy przepływ o okresie 2π. -/
theorem test_half_period : suExp (Real.pi • areaAxis) = centralNeg := by
  apply Subtype.ext
  change exp (Real.pi • areaAxis.val) = -(1 : Spin 1)
  rw [exp_of_sq_neg_one areaAxis.val areaAxis_sq, Real.cos_pi, Real.sin_pi,
    neg_one_smul, zero_smul, add_zero]

/-- Przepływ w jednej chiralności jest nietrywialny, wspólny znak znika. -/
theorem test_pair_period :
    exp (pairLie 1 (Real.pi • areaAxis, (0 : su2))) = -(1 : Op 1) ∧
    exp (pairLie 1 (Real.pi • areaAxis, Real.pi • areaAxis)) = (1 : Op 1) := by
  constructor
  · rw [← pairRep_exp, pairExp, test_half_period, suExp_zero, pairRep_center_left,
      pow_one, neg_one_smul]
  · rw [← pairRep_exp, pairExp, test_half_period, pairRep_center]
    rfl

end SeedCore.V5.B6Spin
end
