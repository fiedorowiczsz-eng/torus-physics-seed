import SeedCore.V5.Green.B8DeltaBoxes
import SeedCore.V5.Green.B8DeltaGrid

/-!
Comparison with a probability average near an arbitrary observation node.
The averaging box is placed entirely within the centered representative,
including when the node is on a seam.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge

namespace SeedCore.V5.B8Delta

variable {k t : ℕ}

theorem boxMass_nonneg (k t : ℕ) (i : Tor k) : 0 ≤ boxMass k t i :=
  mul_nonneg (mul_nonneg (axisMass_nonneg _ _) (axisMass_nonneg _ _)) (axisMass_nonneg _ _)

theorem boxMass_support (i : Tor k) (hi : boxMass k t i ≠ 0) (a : Fin 3) : (i a).val < t := by
  by_contra h
  have he : axisMass t (i a) = 0 := ite_eq_right h
  apply hi
  fin_cases a
  · change axisMass t (i 0) = 0 at he
    rw [boxMass, he, zero_mul, zero_mul]
  · change axisMass t (i 1) = 0 at he
    rw [boxMass, he, mul_zero, zero_mul]
  · change axisMass t (i 2) = 0 at he
    rw [boxMass, he, mul_zero]

theorem boxMass_sum (ht : 1 ≤ t) (hk : t ≤ k + 1) : (∑ i, boxMass k t i) = 1 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_single (0 : Tor k)]
    · simp [boxMass, axisMass]
    · intro i _ hi
      by_contra hh
      apply hi
      funext a
      apply Fin.ext
      have he := boxMass_support i hh a
      change (i a).val = 0
      omega
    · simp
  | succ t ht ih =>
    have he := divergence_sum (boxFlow k t)
    rw [boxFlow_divergence ht (by omega)] at he
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at he
    exact (sub_eq_zero.mp he).symm.trans (ih (by omega))

def nearbyCorner (t : ℕ) (i : Cube k) : Cube k :=
  fun a ↦ ⟨min (i a).val (k + 1 - t), by have := (i a).isLt; omega⟩

theorem nearbyCorner_bound (hk : t ≤ k + 1) (i j : Cube k)
    (hj : boxMass k t j ≠ 0) (a : Fin 3) :
    |grid 1 (nearbyCorner t i + j) a - grid 1 i a| ≤ (t : ℝ) := by
  have hu := boxMass_support j hj a
  have hv := (i a).isLt
  have he : ((nearbyCorner t i + j) a).val ≤ (i a).val + t ∧
      (i a).val ≤ ((nearbyCorner t i + j) a).val + t := by
    simp only [nearbyCorner, Pi.add_apply, Fin.val_add_eq_ite]
    split <;> omega
  have h₁ : (↑((nearbyCorner t i + j) a).val : ℝ) ≤ (i a).val + (t : ℝ) :=
    by exact_mod_cast he.1
  have h₂ : (↑(i a).val : ℝ) ≤ ((nearbyCorner t i + j) a).val + (t : ℝ) :=
    by exact_mod_cast he.2
  rw [grid_apply, grid_apply, abs_le]
  constructor <;> linarith

theorem chargeGreen_nearby_average (ht : 1 ≤ t) (hk : t ≤ k + 1) (p i : Tor k)
    {C : ℝ} (hb : ∀ j, boxMass k t j ≠ 0 →
      |chargeGreen p i - chargeGreen p (nearbyCorner t i + j)| ≤ C) :
    |chargeGreen p i| ≤ 6 / (t : ℝ) + C := by
  let v := nearbyCorner t i
  have he := boxMass_sum ht hk
  calc
    _ = ∑ j, |chargeGreen p i| * boxMass k t j := by rw [← Finset.mul_sum, he, mul_one]
    _ ≤ ∑ j, (|chargeGreen p (v + j)| + C) * boxMass k t j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : boxMass k t j = 0
      · simp [hj]
      refine mul_le_mul_of_nonneg_right ?_ (boxMass_nonneg _ _ _)
      have hu := abs_sub_le (chargeGreen p i) (chargeGreen p (v + j)) 0
      rw [sub_zero, sub_zero, add_comm] at hu
      exact hu.trans (add_le_add le_rfl (hb j hj))
    _ ≤ _ := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, he, mul_one]
      exact add_le_add (boxPair_abs_bound p v ht hk) le_rfl

end SeedCore.V5.B8Delta
