import SeedCore.V5.Green.B8DeltaBisector
import SeedCore.V5.Green.B8DeltaIntegerMonotone
import SeedCore.V5.Green.B8DeltaErrorCoefficient

/-!
Comparison of the squared errors before and after a half-cell shift in
one direction. The two cells paired by reflection either have the same
potential or are separated by a single outward lattice step.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Metric

namespace SeedCore.V5.B8Delta

variable {a : Fin 3} {b x : R3}

def centeredSample (x : R3) := infiniteGreen (paritySite 0 x)

def shiftedLoss (b x : R3) := ‖centeredSample x - green (x - b)‖ ^ 2

def pairedLoss (a : Fin 3) (b x : R3) := shiftedLoss b x + shiftedLoss b (bisect a x)

theorem paritySite_centered (x : R3) (a : Fin 3) :
    paritySite 0 x a = ⌊x a + 1 / 2⌋ := by simp [paritySite, parityShift]

theorem paritySite_reflection (a : Fin 3) (x : R3) :
    paritySite 0 (bisect a x) = integerFlip a (paritySite 0 x) ∨
    paritySite 0 (bisect a x) = integerFlip a (paritySite 0 x) + integerAxis a := by
  let m := paritySite 0 x
  let n := paritySite 0 (bisect a x)
  have he : n a = ⌊-x a + 1⌋ := by
    rw [show n = paritySite 0 (bisect a x) from rfl, paritySite_centered, bisect_same,
      show -x a + 1 / 2 + 1 / 2 = -x a + 1 by ring]
  have h₁ : (-1 : ℤ) < n a + m a := by
    rw [he, show m = paritySite 0 x from rfl, paritySite_centered]
    exact_mod_cast (show (-1 : ℝ) < ((⌊-x a + 1⌋ : ℤ) : ℝ) + (⌊x a + 1 / 2⌋ : ℤ) by
      linarith [Int.lt_floor_add_one (-x a + 1), Int.lt_floor_add_one (x a + 1 / 2)])
  have h₂ : n a + m a < (2 : ℤ) := by
    rw [he, show m = paritySite 0 x from rfl, paritySite_centered]
    exact_mod_cast (show ((⌊-x a + 1⌋ : ℤ) : ℝ) + (⌊x a + 1 / 2⌋ : ℤ) < 2 by
      linarith [Int.floor_le (-x a + 1), Int.floor_le (x a + 1 / 2)])
  have ho (i : Fin 3) (hi : i ≠ a) : n i = m i := by
    unfold n m
    rw [paritySite_centered, paritySite_centered, bisect_other hi]
  change n = integerFlip a m ∨ n = integerFlip a m + integerAxis a
  rcases (show n a = -(m a) ∨ n a = -(m a) + 1 by omega) with hz | hz
  · left
    funext i
    by_cases hi : i = a <;> simp [integerFlip, hi, hz, ho]
  · right
    funext i
    by_cases hi : i = a <;> simp [integerFlip, integerAxis, hi, hz, ho]

theorem centeredSample_bisect (hx : x a ≤ 1 / 4) :
    centeredSample (bisect a x) ≤ centeredSample x := by
  have hn : paritySite 0 x a < 1 := by
    rw [paritySite_centered]
    exact Int.floor_lt.mpr (by push_cast; linarith)
  have hm : 0 ≤ integerFlip a (paritySite 0 x) a := by
    rw [integerFlip, Function.update_self]
    omega
  unfold centeredSample
  rcases paritySite_reflection a x with h | h
  · rw [h, infiniteGreen_even a]
  · rw [h]
    exact (infiniteGreen_step_le hm).trans_eq (infiniteGreen_even a _)

theorem pairedLoss_change (hb : b a = 0) (x : R3) :
    pairedLoss a (b + halfAxis a) x - pairedLoss a b x =
      2 * (centeredSample x - centeredSample (bisect a x)) *
        (green (x - b) - green (bisect a x - b)) := by
  have he : green (x - (b + halfAxis a)) = green (bisect a x - b) := by
    rw [green, green, bisect_distance hb]
  have ht : green (bisect a x - (b + halfAxis a)) = green (x - b) := by
    rw [green, green, ← bisect_distance hb, bisect_bisect]
  simp only [pairedLoss, shiftedLoss, he, ht, Real.norm_eq_abs, sq_abs]
  ring

theorem pairedLoss_step (hb : b a = 0) (hx : x ≠ b) (hy : bisect a x ≠ b) :
    pairedLoss a b x ≤ pairedLoss a (b + halfAxis a) x := by
  rw [← sub_nonneg, pairedLoss_change hb]
  by_cases h : x a ≤ 1 / 4
  · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (centeredSample_bisect h)))
      (sub_nonneg.mpr (green_bisect_le hb h hx))
  · have h' : bisect a x a ≤ 1 / 4 := by rw [bisect_same]; linarith
    have hu := centeredSample_bisect (a := a) h'
    have hv := green_bisect_le hb h' hy
    rw [bisect_bisect] at hu hv
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hu)) (sub_nonpos.mpr hv)

end SeedCore.V5.B8Delta
