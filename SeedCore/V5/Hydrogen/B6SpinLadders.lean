import SeedCore.V5.Hydrogen.B6SpinCoherent

/-!
# Współczynniki drabinek i różniczka czystej potęgi

Oba krańce drabinki są uwzględnione także dla k = 0. Nie dzielimy
przez współrzędne spinora, więc wzory działają również na osiach.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore.L5_SO4Spin

/-- Tożsamość dla szczebla podnoszącego. Pierwiastek z symbolu Newtona
zmienia współczynnik różniczkowania w rzeczywisty szczebel SEED. -/
theorem rung_binom_up (k : ℕ) (r s : Fin (k+1)) (h : r.val + 1 = s.val) :
    rung k r * binomNorm k s = ((k - r.val : ℕ) : ℂ) * binomNorm k r := by
  have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
  have hc : (k.choose s.val : ℝ) * ((r.val : ℝ) + 1) =
      (k.choose r.val : ℝ) * ((k - r.val : ℕ) : ℝ) := by
    rw [← h]
    exact_mod_cast Nat.choose_succ_right_eq k r.val
  have hn : (0 : ℝ) ≤ k - (r.val : ℝ) := sub_nonneg.mpr (by exact_mod_cast hr)
  have he : (((r.val : ℝ) + 1) * ((k : ℝ) - r.val)) * k.choose s.val =
      ((k - r.val : ℕ) : ℝ)^2 * k.choose r.val := by
    rw [← Nat.cast_sub hr, mul_comm _ (k.choose s.val : ℝ), ← mul_assoc, hc]
    ring
  unfold rung binomNorm
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (mul_nonneg (by positivity) hn), he,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Complex.ofReal_mul,
    Complex.ofReal_natCast]

/-- Tożsamość dla sprzężonego szczebla. -/
theorem rung_binom_down (k : ℕ) (r s : Fin (k+1)) (h : r.val + 1 = s.val) :
    rung k r * binomNorm k r = (s.val : ℂ) * binomNorm k s := by
  apply mul_left_cancel₀ (rung_ne_zero k r (by omega))
  rw [← mul_assoc, rung_mul, mul_left_comm (rung k r), rung_binom_up k r s h, ← h,
    Nat.cast_add, Nat.cast_one, Nat.cast_sub (show r.val ≤ k by omega), mul_assoc]

theorem raising_coherent (k : ℕ) (v : Fin 2 → ℂ) (r : Fin (k+1)) :
    (raising k *ᵥ coherent k v) r =
      ((k - r.val : ℕ) : ℂ) * binomNorm k r * v 0 ^ (k - r.val - 1) * v 1 ^ (r.val+1) := by
  rw [mulVec, dotProduct]
  by_cases hr : r.val < k
  · let s : Fin (k+1) := ⟨r.val + 1, by omega⟩
    have hs : r.val + 1 = s.val := rfl
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · rw [raising_apply, ite_eq_left hs, coherent, ← mul_assoc, ← mul_assoc, rung_binom_up k r s hs,
        ← hs, Nat.sub_add_eq]
    · intro t _ ht
      have h : r.val + 1 ≠ t.val := fun e => ht (Fin.ext (e.symm.trans hs))
      rw [raising_apply, ite_eq_right h, zero_mul]
  · have hk : k - r.val = 0 := by omega
    rw [hk, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
    apply Finset.sum_eq_zero
    intro t _
    rw [raising_apply, ite_eq_right (show r.val + 1 ≠ t.val by omega), zero_mul]

theorem lowering_coherent (k : ℕ) (v : Fin 2 → ℂ) (r : Fin (k+1)) :
    (lowering k *ᵥ coherent k v) r =
      (r.val : ℂ) * binomNorm k r * v 0 ^ (k - r.val + 1) * v 1 ^ (r.val-1) := by
  rw [mulVec, dotProduct]
  by_cases hr : 0 < r.val
  · let s : Fin (k+1) := ⟨r.val - 1, by omega⟩
    have hs : s.val + 1 = r.val := by dsimp [s]; omega
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · rw [lowering_apply, ite_eq_left hs, coherent, ← mul_assoc, ← mul_assoc,
        rung_binom_down k s r hs, show k - s.val = k - r.val + 1 by omega]
    · intro t _ ht
      have h : t.val + 1 ≠ r.val := fun e => ht (Fin.ext (Nat.succ.inj (e.trans hs.symm)))
      rw [lowering_apply, ite_eq_right h, zero_mul]
  · have hk : r.val = 0 := by omega
    rw [hk, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
    apply Finset.sum_eq_zero
    intro t _
    rw [lowering_apply, ite_eq_right (show t.val + 1 ≠ r.val by omega), zero_mul]

/-- Wzór na pochodną złożenia z krzywą spinorów o prędkości w. -/
def coherentTangent (k : ℕ) (v w : Fin 2 → ℂ) : Fin (k+1) → ℂ :=
  fun r =>
    binomNorm k r * (((k - r.val : ℕ) : ℂ) * v 0 ^ (k - r.val - 1) * w 0) * v 1 ^ r.val +
      binomNorm k r * v 0 ^ (k - r.val) * ((r.val : ℂ) * v 1 ^ (r.val - 1) * w 1)

theorem power_tangent_radial (n : ℕ) (z : ℂ) :
    (n : ℂ) * z ^ (n-1) * z = (n : ℂ) * z ^ n := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, mul_assoc, pow_succ]

/-- Różniczka na każdym X w rzeczywistej algebrze su(2) jest dokładnie
działaniem `spinLie`, z tą samą konwencją indeksów i czynnikami 1/2. -/
theorem spinLie_coherent (k : ℕ) (X : su2) (v : Fin 2 → ℂ) :
    spinLie k X *ᵥ coherent k v = coherentTangent k v (X.val *ᵥ v) := by
  change spinAction k X.val *ᵥ coherent k v = _
  funext r
  simp only [spinAction, add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, raising_coherent, lowering_coherent, Jz, mulVec_diagonal, weight]
  have h₀ : (X.val *ᵥ v) 0 = X.val 0 0 * v 0 + X.val 0 1 * v 1 := by
    rw [mulVec, dotProduct, Fin.sum_univ_two]
  have h₁ : (X.val *ᵥ v) 1 = X.val 1 0 * v 0 + -X.val 0 0 * v 1 := by
    rw [mulVec, dotProduct, Fin.sum_univ_two, su2_diagonal]
  have hr : r.val ≤ k := Nat.lt_succ_iff.mp r.isLt
  rw [coherent, coherentTangent, h₀, h₁, pow_succ (v 1) r.val, pow_succ (v 0) (k-r.val)]
  rw [mul_add (((k - r.val : ℕ) : ℂ) * _), mul_add ((r.val : ℂ) * _),
    mul_left_comm _ (X.val 0 0), mul_left_comm _ (-X.val 0 0),
    power_tangent_radial, power_tangent_radial, Nat.cast_sub hr]
  ring

end SeedCore.V5.B6Spin
end
