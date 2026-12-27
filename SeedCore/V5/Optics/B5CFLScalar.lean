import SeedCore.V5.Optics.B5CFLMatrix
import SeedCore.V5.Optics.B5CFLNorm

/-!
Dokładna obwiednia normy energetycznej. K-ta potęga bloku zachowuje
formę eliptyczną z parametrem c = 1 − dt² μ / 4. Rozkład na część
obrotową i część symetryczną daje ostrą stałą √(1+k²) + k aż do c = 0.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open Matrix

def criticalFactor (k : ℕ) : ℝ := Real.sqrt (1 + (k : ℝ) ^ 2) + k

theorem criticalFactor_pos (k : ℕ) : 0 < criticalFactor k := by
  unfold criticalFactor
  positivity

theorem criticalFactor_sq (k : ℕ) :
    criticalFactor k ^ 2 = 1 + 2 * (k : ℝ) * criticalFactor k := by
  unfold criticalFactor
  linear_combination Real.sq_sqrt (show 0 ≤ 1 + (k : ℝ) ^ 2 by positivity)

theorem modal_power_form {dt μ : ℝ} (hm : 0 ≤ μ) (ht : dt ^ 2 * μ ≤ 4) (k : ℕ) :
    let c := 1 - dt ^ 2 * μ / 4
    ∃ a b : ℝ, a ^ 2 + μ * c * b ^ 2 = 1 ∧ |b| ≤ (k : ℝ) * |dt| ∧
      modalMatrix dt μ ^ k = !![a, -b * c; μ * b, a] := by
  intro c
  have hc : 0 ≤ c := by unfold c; linarith
  let z := 1 - dt ^ 2 * μ / 2
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (sq_nonneg dt) hm]
  have hi : z ^ 2 + μ * c * dt ^ 2 = 1 := by unfold z c; ring
  induction k with
  | zero =>
    refine ⟨1, 0, by norm_num, by simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    obtain ⟨a, b, hab, hb, hpow⟩ := ih
    have ha : |a| ≤ 1 := by
      have hn := mul_nonneg (mul_nonneg hm hc) (sq_nonneg b)
      rw [abs_le]
      constructor <;> nlinarith only [hn, hab]
    refine ⟨z * a - μ * c * dt * b, dt * a + z * b, ?_, ?_, ?_⟩
    · calc
        _ = (z ^ 2 + μ * c * dt ^ 2) * (a ^ 2 + μ * c * b ^ 2) := by ring
        _ = 1 := by rw [hi, hab, one_mul]
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * |dt|)]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) ha)
        ((mul_le_of_le_one_left (abs_nonneg _) hz).trans hb)
    · rw [pow_succ', hpow]
      change !![z, -dt * c; dt * μ, z] * !![a, -b * c; μ * b, a] = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Dwukrotność energii pojedynczej pary współczynników modalnych. -/
def planeSq (μ x y : ℝ) : ℝ := μ * x ^ 2 + y ^ 2

/-- Nierówność trójkąta w kwadratach. Działa też przy μ = 0. -/
theorem plane_add_bound {μ x y u v R r E : ℝ} (hm : 0 ≤ μ) (hR : 0 < R) (hr : 0 < r)
    (hx : planeSq μ x y ≤ R ^ 2 * E) (hu : planeSq μ u v ≤ r ^ 2 * E) :
    planeSq μ (x + u) (y + v) ≤ (R + r) ^ 2 * E := by
  apply le_of_mul_le_mul_left _ (mul_pos hR hr)
  calc
    _ ≤ (R + r) * (r * planeSq μ x y + R * planeSq μ u v) := by
      unfold planeSq
      linear_combination add_nonneg (mul_nonneg hm (sq_nonneg (r * x - R * u)))
        (sq_nonneg (r * y - R * v))
    _ ≤ (R + r) * (r * (R ^ 2 * E) + R * (r ^ 2 * E)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hx hr.le)
        (mul_le_mul_of_nonneg_left hu hR.le)) (add_pos hR hr).le
    _ = _ := by ring

theorem plane_block_bound {μ a b c r : ℝ} (hm : 0 ≤ μ) (hc : 0 ≤ c) (hu : c ≤ 1)
    (hr : 0 < r) (hi : a ^ 2 + μ * c * b ^ 2 = 1) (hb : μ * b ^ 2 ≤ 4 * r ^ 2)
    (x y : ℝ) :
    planeSq μ (a * x + -b * c * y) (μ * b * x + a * y) ≤
      (Real.sqrt (1 + r ^ 2) + r) ^ 2 * planeSq μ x y := by
  let d := b * (1 - c) / 2
  let f := b * (1 + c) / 2
  have he : 0 ≤ planeSq μ x y := add_nonneg (mul_nonneg hm (sq_nonneg _)) (sq_nonneg _)
  have hd : μ * d ^ 2 ≤ r ^ 2 := by
    have hsq : (1 - c) ^ 2 ≤ 1 := by nlinarith
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hm (sq_nonneg b)), hb]
  have hf : a ^ 2 + μ * f ^ 2 = 1 + μ * d ^ 2 := by
    unfold f d
    linear_combination hi
  rw [show a * x + -b * c * y = (a * x - f * y) + d * y by unfold f d; ring,
    show μ * b * x + a * y = (μ * f * x + a * y) + μ * d * x by unfold f d; ring]
  apply plane_add_bound hm (by positivity) hr
  · rw [Real.sq_sqrt (by positivity)]
    calc
      _ = (a ^ 2 + μ * f ^ 2) * planeSq μ x y := by unfold planeSq; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hf]; exact add_le_add_right hd 1) he
  · calc
      _ = μ * d ^ 2 * planeSq μ x y := by unfold planeSq; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd he

def modalSquare (μ : ℝ) (v : Fin 2 → ℝ) : ℝ := planeSq μ (v 0) (v 1)

theorem modal_power_bound {dt μ : ℝ} (hm : 0 ≤ μ) (ht : dt ^ 2 * μ ≤ 4)
    (k : ℕ) (v : Fin 2 → ℝ) :
    modalSquare μ ((modalMatrix dt μ ^ k) *ᵥ v) ≤ criticalFactor k ^ 2 * modalSquare μ v := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [criticalFactor]
  obtain ⟨a, b, hi, hb, he⟩ := modal_power_form hm ht k
  have hb' : μ * b ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow, sq_abs] at h
    linarith only [mul_le_mul_of_nonneg_left h hm,
      mul_le_mul_of_nonneg_left ht (sq_nonneg (k : ℝ))]
  have hl : 0 ≤ 1 - dt ^ 2 * μ / 4 := by linarith
  have hu : 1 - dt ^ 2 * μ / 4 ≤ 1 := by linarith [mul_nonneg (sq_nonneg dt) hm]
  rw [he]
  simpa [modalSquare, criticalFactor, mulVec, dotProduct, Fin.sum_univ_two] using
    plane_block_bound hm hl hu (by exact_mod_cast hk : (0 : ℝ) < k) hi hb' (v 0) (v 1)

end SeedCore.V5.B5CFL
