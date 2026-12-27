import SeedCore.V5.Green.B8DeltaEnergySum
import SeedCore.V5.Green.B8DeltaLocalForce

/-!
An interior bound on one edge in terms of values of the field and the
forcing on a physical ball. The harmonic remainder is controlled by its
local first moment. The correction only involves nearby charges.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h A : ℝ}

theorem lap_sub_field (u v : Cube k → ℝ) (i : Cube k) :
    lap (n := side k) (fun j ↦ u j - v j) i = lap (n := side k) u i - lap (n := side k) v i := by
  rw [lap_centered, lap_centered, lap_centered, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem corrected_gradient_sum {C : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 32) (ha : 0 < A)
    {u : Cube k → ℝ} (hu : ∀ i, ‖grid h i‖ < 5 → |u i| ≤ A ∧ |lap (n := side k) u i| ≤ A * h ^ 2)
    (a : Fin 3)
    (he : (∑ i ∈ gridBall k h 2, |electro (n := side k) u a i|) * h ^ 2 ≤ C * A) :
    (∑ i ∈ gridBall k 1 (1 / h + 1), |electro (n := side k) u a i - forceField h u a i|) *
      h ^ 2 ≤ (C + (2 * 2 + 3) ^ 3 * 9) * A := by
  have hi : gridBall k 1 (1 / h + 1) ⊆ gridBall k h 2 := by
    intro i hi
    rw [mem_gridBall, norm_grid_rescale, abs_of_pos hh]
    have hb := mul_lt_mul_of_pos_left (mem_gridBall.mp hi) hh
    rw [mul_add, mul_one_div, div_self hh.ne', mul_one] at hb
    linarith
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ ↦ abs_nonneg _)) (sq_nonneg _)).trans ?_
  have hb (i : Cube k) : |electro (n := side k) u a i - forceField h u a i| ≤
      |electro (n := side k) u a i| + 9 * A * h :=
    (abs_sub _ _).trans (add_le_add le_rfl (forceField_bound hh hs ha hu a i))
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i _ ↦ hb i)) (sq_nonneg _)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_mul, add_mul]
  have hc := mul_le_mul_of_nonneg_right
    (card_gridBall_mul_cube_le k hh (by linarith) (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity : 0 ≤ 9 * A)
  exact add_le_add he (by convert hc using 1 <;> ring)

theorem local_slope_center :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 / 32 → 4 ≤ (↑(k / 2) : ℝ) * h →
      ∀ A : ℝ, 0 < A → ∀ u : Cube k → ℝ,
      (∀ i, ‖grid h i‖ < 5 → |u i| ≤ A ∧ |lap (n := side k) u i| ≤ A * h ^ 2) →
      ∀ a, |electro (n := side k) u a (center k)| ≤ B * A * h := by
  obtain ⟨C, hc, hC⟩ := local_gradient_sum
  have hp := barrierCharge_pos
  refine ⟨18 * (C + (2 * 2 + 3) ^ 3 * 9) / barrierCharge + 9, by positivity, ?_⟩
  intro k h hh hs hk A ha u hu a
  let w := fun i : Cube k ↦ electro (n := side k) u a i - forceField h u a i
  have hw (i : Cube k) (hi : ‖grid 1 i‖ < 1 / h) : lap (n := side k) w i = 0 := by
    unfold w
    rw [lap_sub_field, forceField_lap_near hh hs hk u a i hi, sub_self]
  have hi := discrete_interior ((le_div_iff₀ hh).mpr (by linarith) : 32 ≤ 1 / h)
    ((div_le_iff₀ hh).mpr (by linarith)) w hw
  have hu' := corrected_gradient_sum hh hs ha hu a (hC k h hh (by linarith) hk A ha u hu a)
  have he : |w (center k)| ≤ 18 * (C + (2 * 2 + 3) ^ 3 * 9) / barrierCharge * A * h := by
    apply (mul_le_mul_iff_right₀ hp).mp
    refine hi.trans ?_
    change (∑ i ∈ gridBall k 1 (1 / h + 1), |w i|) * h ^ 2 ≤ _ at hu'
    convert mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ 18 * h) using 1 <;>
      field_simp
  have ht := abs_sub_le (electro (n := side k) u a (center k)) (forceField h u a (center k)) 0
  rw [sub_zero, sub_zero] at ht
  exact ht.trans ((add_le_add he (forceField_bound hh hs ha hu a (center k))).trans_eq (by ring))

end SeedCore.V5.B8Delta
