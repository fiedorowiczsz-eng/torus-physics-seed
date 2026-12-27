import SeedCore.V5.Green.B8DeltaLocalEnergy

/-!
Square and first moment bounds on local edge differences. Both are
scaled to a fixed physical ball independently of the size of the torus.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h A : ℝ}

theorem local_energy_test (u : Cube k → ℝ) (h : ℝ) (a : Fin 3) :
    (∑ i ∈ gridBall k h 2, (electro (n := side k) u a i) ^ 2) ≤
      ∑ i : Cube k, (cutoff 2 (grid h i) * (2 * u i * lap (n := side k) u i) -
        u i ^ 2 * gridLap h (cutoff 2) i) := by
  let v := fun i : Cube k ↦ cutoff 2 (grid h i)
  let w := fun i : Cube k ↦ u i ^ 2
  have he := lap_reciprocity (n := side k) v w
  rw [Finset.sum_sub_distrib]
  change _ ≤ _ - ∑ i : Cube k, w i * lap (n := side k) v i
  rw [← he, ← Finset.sum_sub_distrib, gridBall, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hv : 0 ≤ v i := unitCut.nonneg
  have hb := mul_le_mul_of_nonneg_left (lap_square_edge u i a) hv
  rw [mul_sub] at hb
  by_cases hi : ‖grid h i‖ < 2
  · rw [ite_eq_left hi]
    have hi' : v i = 1 := cutoff_one (by norm_num) hi.le
    exact le_trans (le_of_eq (by rw [hi', one_mul])) hb
  · rw [ite_eq_right hi]
    exact (mul_nonneg hv (sq_nonneg _)).trans hb

theorem local_gradient_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 → 4 ≤ (↑(k / 2) : ℝ) * h →
      ∀ A : ℝ, 0 < A → ∀ u : Cube k → ℝ,
      (∀ i, ‖grid h i‖ < 5 → |u i| ≤ A ∧ |lap (n := side k) u i| ≤ A * h ^ 2) →
      ∀ a, (∑ i ∈ gridBall k h 2, (electro (n := side k) u a i) ^ 2) * h ≤ C * A ^ 2 := by
  obtain ⟨B, hb, hB⟩ := energy_cutoff_lap
  refine ⟨(2 * 5 + 3) ^ 3 * (2 + B), by positivity, ?_⟩
  intro k h hh hs hk A ha u hu a
  let f := fun i : Cube k ↦ cutoff 2 (grid h i) * (2 * u i * lap (n := side k) u i) -
    u i ^ 2 * gridLap h (cutoff 2) i
  have hz (i : Cube k) (hi : 5 ≤ ‖grid h i‖) : f i = 0 := by
    unfold f
    rw [compact_gridLap_support hh hs hk (fun _ hx ↦ cutoff_zero (by norm_num) (by linarith))
        i (by linarith), cutoff_zero (by norm_num) (by linarith), zero_mul, mul_zero, sub_zero]
  have he := norm_grid_sum_le hh hs (by norm_num : (0 : ℝ) ≤ 5) hz
    (by positivity : 0 ≤ (2 + B) * A ^ 2 * h ^ 2)
    (fun i ↦ by rw [Real.norm_eq_abs]; exact local_energy_point hh hs hk hb (hB k h hh hk) u ha hu i)
  rw [Real.norm_eq_abs] at he
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hh)).mp
  have h₁ := (local_energy_test u h a).trans (le_abs_self (∑ i, f i))
  convert (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ h ^ 3)).trans he using 1 <;> ring

theorem local_gradient_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 → 4 ≤ (↑(k / 2) : ℝ) * h →
      ∀ A : ℝ, 0 < A → ∀ u : Cube k → ℝ,
      (∀ i, ‖grid h i‖ < 5 → |u i| ≤ A ∧ |lap (n := side k) u i| ≤ A * h ^ 2) →
      ∀ a, (∑ i ∈ gridBall k h 2, |electro (n := side k) u a i|) * h ^ 2 ≤ C * A := by
  obtain ⟨B, hb, hB⟩ := local_gradient_energy
  refine ⟨B + (2 * 2 + 3) ^ 3, by positivity, ?_⟩
  intro k h hh hs hk A ha u hu a
  have he := hB k h hh hs hk A ha u hu a
  have hc := mul_le_mul_of_nonneg_right (card_gridBall_mul_cube_le k hh hs
    (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg A)
  let d := electro (n := side k) u a
  have hp (i : Cube k) : |d i| * h ^ 2 * A ≤ (d i) ^ 2 * h + h ^ 3 * A ^ 2 := by
    have hu := mul_nonneg (sq_nonneg (|d i| - A * h)) hh.le
    have h₁ := mul_nonneg (abs_nonneg (d i)) (by positivity : 0 ≤ h ^ 2 * A)
    have h₂ := congrArg (fun z ↦ z * h) (sq_abs (d i))
    linarith
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ ↦ hp i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact (add_le_add he hc).trans_eq (by ring)

end SeedCore.V5.B8Delta
