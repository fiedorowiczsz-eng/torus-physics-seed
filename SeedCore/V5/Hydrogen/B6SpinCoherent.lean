import SeedCore.L5_SO4Spin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-!
# Symetryczna potęga w bazie wagowej SEED

Wektor `coherent k v` to współrzędne czystej potęgi symetrycznej. Drugą
współrzędną spinora liczymy indeksem od zera, zgodnie z konwencją `Jz`.
Do rekonstrukcji macierzy wystarczy k+1 spinorów (1,i). Odwracalność
macierzy próbek wynika z wyznacznika Vandermonde'a.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore.L5_SO4Spin

/-- Niezerowy czynnik normalizujący wektor wagi k/2 − r. -/
def binomNorm (k : ℕ) (r : Fin (k+1)) : ℂ :=
  (Real.sqrt (k.choose r.val : ℝ) : ℂ)

theorem binomNorm_ne_zero (k : ℕ) (r : Fin (k+1)) : binomNorm k r ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  apply (Real.sqrt_pos.mpr _).ne'
  exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp r.isLt)

theorem binomNorm_mul (k : ℕ) (r : Fin (k+1)) :
    binomNorm k r * binomNorm k r = (k.choose r.val : ℂ) := by
  rw [binomNorm, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
  exact Complex.ofReal_natCast _

/-- Czysta potęga symetryczna spinora w znormalizowanej bazie. -/
def coherent (k : ℕ) (v : Fin 2 → ℂ) : Fin (k+1) → ℂ :=
  fun r => binomNorm k r * v 0 ^ (k - r.val) * v 1 ^ r.val

theorem coherent_smul (k : ℕ) (z : ℂ) (v : Fin 2 → ℂ) :
    coherent k (z • v) = z ^ k • coherent k v := by
  funext r
  have hr : k - r.val + r.val = k := Nat.sub_add_cancel (Nat.lt_succ_iff.mp r.isLt)
  simp only [coherent, Pi.smul_apply, smul_eq_mul, mul_pow]
  calc
    _ = z ^ (k-r.val) * z ^ r.val * (binomNorm k r * v 0 ^ (k-r.val) * v 1 ^ r.val) := by ring
    _ = _ := by rw [← pow_add, hr]

theorem coherent_star (k : ℕ) (v : Fin 2 → ℂ) :
    star (coherent k v) = coherent k (star v) := by
  funext r
  simp [coherent, binomNorm]

/-- Leżąca u podstaw konstrukcji tożsamość dwumianowa dla formy dwuliniowej. -/
theorem coherent_dot (k : ℕ) (u v : Fin 2 → ℂ) :
    coherent k u ⬝ᵥ coherent k v = (u ⬝ᵥ v)^k := by
  rw [dotProduct, dotProduct, Fin.sum_univ_two, add_comm (u 0 * v 0), add_pow, Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← binomNorm_mul k r, mul_pow, mul_pow, coherent, coherent]
  ring

/-- Wersja hermitowska wprost dla kolumn zespolonych. -/
theorem coherent_gram (k : ℕ) (u v : Fin 2 → ℂ) :
    star (coherent k u) ⬝ᵥ coherent k v = (star u ⬝ᵥ v)^k := by
  rw [coherent_star, coherent_dot]

/-- Spinory interpolacyjne. -/
def sample {k : ℕ} (i : Fin (k+1)) : Fin 2 → ℂ := ![1, (i.val : ℂ)]

/-- Wiersz o indeksie i zawiera współrzędne potęgi spinora (1,i). -/
def samples (k : ℕ) : Spin k := Matrix.of fun i => coherent k (sample i)

theorem samples_factor (k : ℕ) :
    samples k = vandermonde (fun i : Fin (k+1) => (i.val : ℂ)) * diagonal (binomNorm k) := by
  apply Matrix.ext
  intro i r
  rw [mul_diagonal, vandermonde_apply]
  change binomNorm k r * (1 : ℂ)^(k - r.val) * (i.val : ℂ)^r.val = _
  rw [one_pow, mul_one, mul_comm]

theorem samples_det (k : ℕ) : IsUnit (samples k).det := by
  rw [samples_factor, det_mul, det_diagonal, isUnit_iff_ne_zero]
  refine mul_ne_zero (det_vandermonde_ne_zero_iff.mpr ?_)
    (Finset.prod_ne_zero_iff.mpr fun r _ => binomNorm_ne_zero k r)
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℂ) h)

/-- Testowanie na potęgach symetrycznych rozróżnia kolumny. -/
theorem coherent_ext {k : ℕ} {u v : Fin (k+1) → ℂ}
    (h : ∀ x : Fin 2 → ℂ, coherent k x ⬝ᵥ u = coherent k x ⬝ᵥ v) : u = v := by
  apply (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (samples k)).mpr (samples_det k)))
  funext i
  exact h (sample i)

/-- Działanie na wszystkich czystych potęgach wyznacza operator. -/
theorem coherent_ext_matrix {k : ℕ} {M N : Spin k}
    (h : ∀ x : Fin 2 → ℂ, M *ᵥ coherent k x = N *ᵥ coherent k x) : M = N := by
  apply Matrix.ext
  intro i j
  suffices M i = N i from congrFun this j
  apply coherent_ext
  intro x
  rw [dotProduct_comm, dotProduct_comm _ (N i)]
  exact congrFun (h x) i

/-- Zmieniamy spinor w każdym wierszu przez prawostronne mnożenie przez X. -/
def movedSamples (k : ℕ) (X : Spin 1) : Spin k :=
  Matrix.of fun i => coherent k (sample i ᵥ* X)

/-- Macierz symetrycznej potęgi. Definicja działa na wszystkich macierzach 2×2. -/
def symPower (k : ℕ) (X : Spin 1) : Spin k := (samples k)⁻¹ * movedSamples k X

/-- Zgodność z działaniem na spinorach, również poza zbiorem próbek. -/
theorem symPower_coherent (k : ℕ) (X : Spin 1) (v : Fin 2 → ℂ) :
    symPower k X *ᵥ coherent k v = coherent k (X *ᵥ v) := by
  have h : movedSamples k X *ᵥ coherent k v = samples k *ᵥ coherent k (X *ᵥ v) := by
    funext i
    change coherent k (sample i ᵥ* X) ⬝ᵥ coherent k v =
      coherent k (sample i) ⬝ᵥ coherent k (X *ᵥ v)
    rw [coherent_dot, coherent_dot, dotProduct_mulVec]
  rw [symPower, ← mulVec_mulVec, h, mulVec_mulVec, nonsing_inv_mul _ (samples_det k),
    one_mulVec]

theorem continuous_coherent (k : ℕ) : Continuous (coherent k) := by
  apply continuous_pi
  intro r
  exact (continuous_const.mul ((continuous_apply 0).pow _)).mul ((continuous_apply 1).pow _)

theorem continuous_symPower (k : ℕ) : Continuous (symPower k) := by
  apply Continuous.matrix_mul continuous_const
  apply continuous_matrix
  intro i r
  exact (continuous_apply r).comp ((continuous_coherent k).comp
    (continuous_const.matrix_vecMul continuous_id))

end SeedCore.V5.B6Spin
end
