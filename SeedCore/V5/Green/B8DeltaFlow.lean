import SeedCore.V5.Green.B8DeltaLattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
An explicit flow on a cubic three-torus. At each step we spread a
uniform probability on a t by t by t box to the next larger box. Each of the
three axial flows factors into three one-dimensional arrays. This permits
bounds independent of the side length.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge Real

namespace SeedCore.V5.B8Delta

variable {m t : ℕ}

/-- Uniform mass on the first t nodes of the cyclic axis. -/
def axisMass (t : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i.val < t then 1 / (t : ℝ) else 0

/-- Flow moving a uniform interval of size t to one of size t+1. -/
def axisFlow (t : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i.val < t then (i.val + 1 : ℝ) / (t * (t + 1 : ℝ)) else 0

theorem axisFlow_diff (ht : 0 < t) (hm : t ≤ m) (i : Fin (m + 1)) :
    axisFlow t i - axisFlow t (i - 1) = axisMass t i - axisMass (t + 1) i := by
  by_cases hi : i = 0
  · subst i
    simp only [axisFlow, axisMass, Fin.val_zero, zero_sub, Fin.coe_neg_one,
      ht, Nat.succ_pos t, not_lt.mpr hm, ite_true, ite_false, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one, zero_add, sub_zero]
    field_simp
    ring
  have hp : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi)
  unfold axisFlow axisMass
  rw [Fin.val_sub_one_of_ne_zero hi, Nat.cast_sub hp, Nat.cast_one, sub_add_cancel,
    Nat.cast_add, Nat.cast_one]
  rcases lt_trichotomy i.val t with h | h | h
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (show i.val - 1 < t by omega),
      ite_eq_left (show i.val < t + 1 by omega)]
    field_simp
    ring
  · rw [ite_eq_right (show ¬i.val < t by omega), ite_eq_right (show ¬i.val < t by omega),
      ite_eq_left (show i.val - 1 < t by omega),
      ite_eq_left (show i.val < t + 1 by omega), h]
    field_simp
  · simp [show ¬i.val < t by omega, show ¬i.val - 1 < t by omega,
      show ¬i.val < t + 1 by omega]

theorem axisMass_sum (ht : 0 < t) (hm : t ≤ m + 1) :
    (∑ i : Fin (m + 1), axisMass t i) = 1 := by
  let f (i : ℕ) : ℝ := if i < t then 1 / (t : ℝ) else 0
  have he : (∑ i ∈ Finset.range t, f i) = ∑ i ∈ Finset.range (m + 1), f i := by
    refine Finset.sum_subset (Finset.range_mono hm) ?_
    intro i _ hi
    simp [f, show ¬i < t from mt Finset.mem_range.mpr hi]
  change (∑ i : Fin (m + 1), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f, ← he]
  calc
    _ = ∑ _i ∈ Finset.range t, 1 / (t : ℝ) := by
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [f, ite_eq_left (Finset.mem_range.mp hi)]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

theorem axisMass_nonneg (t : ℕ) (i : Fin (m + 1)) : 0 ≤ axisMass t i := by
  unfold axisMass
  split <;> positivity

theorem axisMass_le (t : ℕ) (i : Fin (m + 1)) : |axisMass t i| ≤ 1 / (t : ℝ) := by
  rw [abs_of_nonneg (axisMass_nonneg _ _)]
  unfold axisMass
  split
  · exact le_rfl
  · positivity

theorem axisFlow_le (ht : 0 < t) (i : Fin (m + 1)) : |axisFlow t i| ≤ axisMass t i := by
  unfold axisFlow axisMass
  split
  next hi =>
    rw [abs_of_nonneg (by positivity)]
    have h : (i.val : ℝ) < t := by exact_mod_cast hi
    field_simp
    linarith
  next => simp

def boxMass (m t : ℕ) (i : Tor m) : ℝ :=
  axisMass t (i 0) * axisMass t (i 1) * axisMass t (i 2)

/-- The three factors use the new weights on axes already updated. -/
def boxFlow (m t : ℕ) : LinkArray (side m) :=
  ![fun i ↦ axisFlow t (i 0) * axisMass t (i 1) * axisMass t (i 2),
    fun i ↦ axisMass (t + 1) (i 0) * axisFlow t (i 1) * axisMass t (i 2),
    fun i ↦ axisMass (t + 1) (i 0) * axisMass (t + 1) (i 1) * axisFlow t (i 2)]

theorem boxFlow_divergence (ht : 0 < t) (hm : t ≤ m) :
    divergence (boxFlow m t) = boxMass m t - boxMass m (t + 1) := by
  funext i
  have hd (j : Fin (m + 1)) :
      axisFlow t (j - 1) = axisFlow t j - (axisMass t j - axisMass (t + 1) j) := by
    linarith [axisFlow_diff ht hm j]
  simp [divergence, diff, before, boxFlow, boxMass, Fin.sum_univ_succ, Function.update, hd]
  ring

theorem boxFlow_axis_bound (m : ℕ) (ht : 0 < t) (a : Fin 3) (i : Tor m) :
    |boxFlow m t a i| ≤ axisMass t (i a) * (1 / (t : ℝ)) ^ 2 := by
  have hu (j : Fin (m + 1)) : |axisMass (t + 1) j| ≤ 1 / (t : ℝ) :=
    (axisMass_le (t + 1) j).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ t))
  have hb (j : Fin (m + 1)) := axisMass_le t j
  have hf (j : Fin (m + 1)) := axisFlow_le ht j
  have hpos (j : Fin (m + 1)) := axisMass_nonneg t j
  fin_cases a
  · change |axisFlow t (i 0) * axisMass t (i 1) * axisMass t (i 2)| ≤ _
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (hf _) (hb _) (abs_nonneg _) (hpos _))
      (hb _) (abs_nonneg _) (mul_nonneg (hpos _) (by positivity))
  · change |axisMass (t + 1) (i 0) * axisFlow t (i 1) * axisMass t (i 2)| ≤ _
    rw [mul_comm (axisMass (t + 1) (i 0)), abs_mul, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (hf _) (hu _) (abs_nonneg _) (hpos _))
      (hb _) (abs_nonneg _) (mul_nonneg (hpos _) (by positivity))
  · change |axisMass (t + 1) (i 0) * axisMass (t + 1) (i 1) * axisFlow t (i 2)| ≤ _
    rw [mul_comm _ (axisFlow t (i 2)), abs_mul, abs_mul, sq]
    exact mul_le_mul (hf _) (mul_le_mul (hu _) (hu _) (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hpos _)

end SeedCore.V5.B8Delta
