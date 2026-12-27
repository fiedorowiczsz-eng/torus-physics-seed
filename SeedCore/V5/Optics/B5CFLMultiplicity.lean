import SeedCore.V5.Optics.B5CFLJordan
import Mathlib.Algebra.Polynomial.RingDivision

/-!
Krotność −1 wynosi dwa w pojedynczym bloku. Dla całego kroku należy
uwzględnić wszystkie mody krytyczne. Przy niezerowym kroku krotność
algebraiczna jest dwa razy większa od wymiaru przestrzeni własnej.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open Polynomial Module.End

theorem critical_double_root {dt μ : ℝ} (h : dt ^ 2 * μ = 4) :
    (modalMatrix dt μ).charpoly.rootMultiplicity (-1) = 2 := by
  rw [critical_charpoly h]
  simpa only [map_neg, map_one, sub_neg_eq_add] using
    (Polynomial.rootMultiplicity_X_sub_C_pow (-1 : ℝ) 2)

theorem modal_neg_multiplicity (dt μ : ℝ) :
    (modalMatrix dt μ).charpoly.rootMultiplicity (-1) = if dt ^ 2 * μ = 4 then 2 else 0 := by
  split
  · rename_i h
    exact critical_double_root h
  · rename_i h
    apply Polynomial.rootMultiplicity_eq_zero
    intro hr
    rw [modal_charpoly, Polynomial.IsRoot, eval_add, eval_sub, eval_pow, eval_mul, eval_C,
      eval_X, eval_one] at hr
    exact h (by linarith)

namespace Medium

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

theorem yee_neg_algebraic (dt : ℝ) :
    (M.yee dt).charpoly.rootMultiplicity (-1) =
      2 * Finset.card {i : ModeIndex n | dt ^ 2 * M.eigenvalue i = 4} := by
  let p := fun i => (modalMatrix dt (M.eigenvalue i)).charpoly
  have hn (i) : p i ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hm (s : Finset (ModeIndex n)) :
      (∏ i ∈ s, p i).rootMultiplicity (-1) =
        ∑ i ∈ s, (p i).rootMultiplicity (-1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (hn i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j))), ih]
  have hc : (M.yee dt).charpoly = ∏ i, p i := by
    rw [yee_charpoly]
    simp only [p, modal_charpoly]
  rw [hc, hm]
  simp only [p, modal_neg_multiplicity, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_comm _ _

theorem negative_eigenspace_iff {dt : ℝ} (hd : dt ≠ 0) (s : State n) :
    s ∈ eigenspace (M.yee dt) (-1) ↔
      s.1 = 0 ∧ M.weight s.2 ∈ eigenspace M.normalizedK (4 / dt ^ 2) := by
  rw [mem_eigenspace_iff, neg_one_smul, yee_apply, step_neg_iff, mem_eigenspace_iff,
    normalizedK_weight, ← map_smul M.weight, M.weight.injective.eq_iff]
  apply and_congr_right
  intro _
  have hn := pow_ne_zero 2 hd
  constructor
  · intro h
    rw [← inv_smul_smul₀ hn (M.K s.2), h, smul_smul, div_eq_inv_mul]
  · intro h
    rw [h, smul_smul, mul_div_cancel₀ _ hn]

def negativeEigenspaceEquiv {dt : ℝ} (hd : dt ≠ 0) :
    eigenspace (M.yee dt) (-1) ≃ₗ[ℝ] eigenspace M.normalizedK (4 / dt ^ 2) where
  toFun s := ⟨M.weight s.val.2, ((M.negative_eigenspace_iff hd _).mp s.property).2⟩
  invFun v := ⟨(0, M.weight.symm v.val), (M.negative_eigenspace_iff hd _).mpr
    ⟨rfl, by simpa only [LinearEquiv.apply_symm_apply] using v.property⟩⟩
  left_inv s := Subtype.ext (Prod.ext
    ((M.negative_eigenspace_iff hd _).mp s.property).1.symm (M.weight.symm_apply_apply _))
  right_inv v := Subtype.ext (M.weight.apply_symm_apply _)
  map_add' s t := Subtype.ext (map_add M.weight s.val.2 t.val.2)
  map_smul' c s := Subtype.ext (map_smul M.weight c s.val.2)

theorem yee_neg_geometric {dt : ℝ} (hd : dt ≠ 0) :
    Module.finrank ℝ (eigenspace (M.yee dt) (-1)) =
      Finset.card {i : ModeIndex n | dt ^ 2 * M.eigenvalue i = 4} := by
  rw [(M.negativeEigenspaceEquiv hd).finrank_eq,
    ← M.normalizedK_symmetric.card_filter_eigenvalues_eq rfl (4 / dt ^ 2)]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  change M.eigenvalue i = 4 / dt ^ 2 ↔ _
  rw [eq_div_iff (pow_ne_zero 2 hd), mul_comm]

theorem yee_negative_multiplicities {dt : ℝ} (hd : dt ≠ 0) :
    (M.yee dt).charpoly.rootMultiplicity (-1) =
      2 * Module.finrank ℝ (eigenspace (M.yee dt) (-1)) := by
  rw [M.yee_neg_algebraic, M.yee_neg_geometric hd]

end Medium
end SeedCore.V5.B5CFL
