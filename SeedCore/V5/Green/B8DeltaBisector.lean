import SeedCore.V5.Green.B8DeltaTorusCubic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
Reflection about the perpendicular bisector of the segment joining
the origin to a half-cell shift. Lebesgue measure is preserved. The
reflection exchanges distances to the two poles even after a shift
in the perpendicular plane.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real

namespace SeedCore.V5.B8Delta

variable {a : Fin 3} {b x : R3}

theorem flipPoint_involutive (a : Fin 3) : Function.Involutive (flipPoint a) := by
  intro x
  ext i
  by_cases h : i = a <;> simp [flipPoint, h]

def flipIsometry (a : Fin 3) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun := flipPoint a
  invFun := flipPoint a
  left_inv := flipPoint_involutive a
  right_inv := flipPoint_involutive a
  map_add' x y := by
    ext i
    by_cases h : i = a <;> simp [flipPoint, h]
    abel
  map_smul' t x := by
    ext i
    by_cases h : i = a <;> simp [flipPoint, h]
  norm_map' := norm_flipPoint a

def halfAxis (a : Fin 3) := (1 / 2 : ℝ) • axes a

def bisect (a : Fin 3) (x : R3) := flipPoint a x + halfAxis a

@[simp] theorem halfAxis_same (a : Fin 3) : halfAxis a a = 1 / 2 := by simp [halfAxis, axes]

theorem halfAxis_other {i : Fin 3} (h : i ≠ a) : halfAxis a i = 0 := by
  simp [halfAxis, axes, h]

@[simp] theorem bisect_same (a : Fin 3) (x : R3) : bisect a x a = -x a + 1 / 2 := by
  simp [bisect, flipPoint]

theorem bisect_other {i : Fin 3} (h : i ≠ a) (x : R3) : bisect a x i = x i := by
  simp [bisect, flipPoint, h, halfAxis_other h]

@[simp] theorem bisect_bisect (a : Fin 3) (x : R3) : bisect a (bisect a x) = x := by
  ext i
  by_cases hi : i = a
  · subst i
    rw [bisect_same, bisect_same]
    ring
  · rw [bisect_other hi, bisect_other hi]

theorem bisect_measure (a : Fin 3) : MeasurePreserving (bisect a) volume volume :=
  (measurePreserving_add_right volume (halfAxis a)).comp (flipIsometry a).measurePreserving

theorem integral_bisect (a : Fin 3) (f : R3 → ℝ) : (∫ x, f (bisect a x)) = ∫ y, f y := by
  have he := (flipIsometry a).measurePreserving.integral_comp
    (flipIsometry a).toMeasurableEquiv.measurableEmbedding (fun x ↦ f (x + halfAxis a))
  exact he.trans (integral_add_right_eq_self f (halfAxis a))

theorem bisect_distance (hb : b a = 0) (x : R3) :
    ‖bisect a x - b‖ = ‖x - (b + halfAxis a)‖ := by
  have he : bisect a x - b = flipPoint a (x - (b + halfAxis a)) := by
    ext i
    by_cases hi : i = a
    · subst i
      simp [flipPoint, hb]
      ring
    · simp [flipPoint, hi, bisect_other hi, halfAxis_other hi]
  rw [he, norm_flipPoint]

theorem bisect_square (hb : b a = 0) (x : R3) :
    ‖bisect a x - b‖ ^ 2 - ‖x - b‖ ^ 2 = 1 / 4 - x a := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · rw [PiLp.sub_apply, PiLp.sub_apply, bisect_same, hb]
    ring
  · intro i _ hi
    rw [PiLp.sub_apply, PiLp.sub_apply, bisect_other hi, sub_self]
  · simp

theorem green_bisect_le (hb : b a = 0) (hx : x a ≤ 1 / 4) (hn : x ≠ b) :
    green (bisect a x - b) ≤ green (x - b) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have he : ‖x - b‖ ≤ ‖bisect a x - b‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [bisect_square hb x])
  unfold green
  gcongr

theorem green_bisect_lt (hb : b a = 0) (hx : x a < 1 / 4) (hn : x ≠ b) :
    green (bisect a x - b) < green (x - b) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have he : ‖x - b‖ < ‖bisect a x - b‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [bisect_square hb x])
  unfold green
  gcongr

end SeedCore.V5.B8Delta
