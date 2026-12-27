import SeedCore.V5.Green.B8DeltaIntegerGrid

/-!
For an even function on an integer segment, a bound on the centered
second difference implies a quadratic estimate with the factor 1/2.
This argument needs no extension to a real variable.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B8Delta

theorem evenLine_gap (g : ℤ → ℝ) (hg : ∀ z, g (-z) = g z) (m : ℤ) (A : ℝ)
    (hu : ∀ z : ℤ, (z : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 → |g (z + 1) + g (z - 1) - 2 * g z| ≤ A) :
    |g m - g 0| ≤ A / 2 * (m : ℝ) ^ 2 := by
  have he (n : ℕ) (hn : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2) :
      |g n - g 0| ≤ A / 2 * (n : ℝ) ^ 2 ∧
        |g ((n : ℤ) + 1) - g n| ≤ A / 2 * (2 * (n : ℝ) + 1) := by
    induction n with
    | zero =>
      have h := hu 0 (by rw [Int.cast_zero]; exact hn)
      rw [zero_add, zero_sub, hg, abs_le] at h
      simp only [Nat.cast_zero, zero_add, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, le_refl, true_and, abs_le]
      constructor <;> linarith
    | succ n ih =>
      have h := hu ((n : ℤ) + 1) (by push_cast; push_cast at hn; exact hn)
      rw [add_sub_cancel_right, abs_le] at h
      have h₀ : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        refine le_trans ?_ hn
        gcongr
        omega
      obtain ⟨h₁, h₂⟩ := ih h₀
      rw [abs_le] at h₁ h₂
      push_cast
      rw [abs_le, abs_le]
      constructor <;> constructor <;> linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = (n : ℤ) ∨ m = -(n : ℤ) := ⟨m.natAbs, by omega⟩
  rcases hn with h | h <;> subst m
  · simpa only [Int.cast_natCast] using (he n (by rw [Int.cast_natCast])).1
  · rw [hg, Int.cast_neg, neg_sq, Int.cast_natCast]
    exact (he n (by rw [Int.cast_neg, neg_sq, Int.cast_natCast])).1

theorem integerPoint_update_sq (m : Z3) (a : Fin 3) (z : ℤ) :
    ‖integerPoint (Function.update m a z)‖ ^ 2 =
      ‖integerPoint m‖ ^ 2 - (m a : ℝ) ^ 2 + (z : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  fin_cases a <;> simp [Fin.sum_univ_three] <;> ring

theorem integerPoint_update_le (m : Z3) (a : Fin 3) (z : ℤ)
    (hz : (z : ℝ) ^ 2 ≤ (m a : ℝ) ^ 2) :
    ‖integerPoint (Function.update m a z)‖ ≤ ‖integerPoint m‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [integerPoint_update_sq]
  linarith

theorem integerPoint_clear_le (m : Z3) (a : Fin 3) :
    ‖integerPoint (Function.update m a 0)‖ ≤ ‖integerPoint m‖ :=
  integerPoint_update_le m a 0 (by rw [Int.cast_zero, zero_pow (by decide : 2 ≠ 0)]; positivity)

theorem integerPoint_one_le {m : Z3} (hm : m ≠ 0) : 1 ≤ ‖integerPoint m‖ := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hm
  change m a ≠ 0 at ha
  have hb : (1 : ℤ) ≤ |m a| := by have hp := abs_pos.mpr ha; omega
  have he := PiLp.norm_apply_le (integerPoint m) a
  rw [Real.norm_eq_abs, integerPoint_apply] at he
  exact le_trans (by exact_mod_cast hb) he

end SeedCore.V5.B8Delta
