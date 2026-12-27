import SeedCore.V5.Optics.B5CFLWeights

/-!
Normy ℓ² względem miary liczącej na skończonym torusie. Zwykła instancja
normy na typie funkcyjnym byłaby normą maksimum. Tutaj obie normy są
normami euklidesowymi po jawnym liniowym zebraniu współrzędnych.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge

variable {n : Fin 3 → ℕ}

def collectLinks (n : Fin 3 → ℕ) : LinkArray n ≃ₗ[ℝ] LinkSpace n where
  toFun A := WithLp.toLp 2 fun i => A i.1 i.2
  invFun v a x := v (a, x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def collectState (n : Fin 3 → ℕ) :
    State n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 3 × Sites n) where
  toFun s := WithLp.toLp 2 fun i => ![s.1, s.2] i.1 i.2.1 i.2.2
  invFun v := (fun a x => v (0, a, x), fun a x => v (1, a, x))
  left_inv _ := rfl
  right_inv v := by
    ext ⟨i, a, x⟩
    fin_cases i <;> rfl
  map_add' s t := by
    ext ⟨i, a, x⟩
    fin_cases i <;> rfl
  map_smul' c s := by
    ext ⟨i, a, x⟩
    fin_cases i <;> rfl

def linkL2 (A : LinkArray n) : ℝ := ‖collectLinks n A‖

def stateL2 (s : State n) : ℝ := ‖collectState n s‖

theorem linkL2_sq (A : LinkArray n) :
    linkL2 A ^ 2 = ∑ a, ∑ x, A a x ^ 2 := by
  rw [linkL2, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

theorem stateL2_sq (s : State n) :
    stateL2 s ^ 2 = linkL2 s.1 ^ 2 + linkL2 s.2 ^ 2 := by
  rw [stateL2, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
    linkL2, linkL2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem first_le_stateL2 (s : State n) : linkL2 s.1 ≤ stateL2 s := by
  rw [← sq_le_sq₀ (show 0 ≤ linkL2 s.1 from norm_nonneg _)
      (show 0 ≤ stateL2 s from norm_nonneg _), stateL2_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem second_le_stateL2 (s : State n) : linkL2 s.2 ≤ stateL2 s := by
  rw [← sq_le_sq₀ (show 0 ≤ linkL2 s.2 from norm_nonneg _)
      (show 0 ≤ stateL2 s from norm_nonneg _), stateL2_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem linkL2_pos {A : LinkArray n} (h : A ≠ 0) : 0 < linkL2 A := by
  apply norm_pos_iff.mpr
  intro hz
  exact h ((collectLinks n).injective (hz.trans (map_zero _).symm))

theorem stateL2_pos {s : State n} (h : s ≠ 0) : 0 < stateL2 s := by
  apply norm_pos_iff.mpr
  intro hz
  exact h ((collectState n).injective (hz.trans (map_zero _).symm))

theorem linkL2_smul (c : ℝ) (A : LinkArray n) :
    linkL2 (c • A) = |c| * linkL2 A := by
  rw [linkL2, map_smul, norm_smul, Real.norm_eq_abs]
  rfl

theorem stateL2_smul (c : ℝ) (s : State n) :
    stateL2 (c • s) = |c| * stateL2 s := by
  rw [stateL2, map_smul, norm_smul, Real.norm_eq_abs]
  rfl

end SeedCore.V5.B5CFL
