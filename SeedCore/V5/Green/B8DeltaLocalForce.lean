import SeedCore.V5.Green.B8DeltaLocalEnergy

/-!
A local correction for an inhomogeneous equation. Its discrete gradient
is controlled by the absolute flux estimate on slices. Only gradients
are needed, so the subtracted constant source cancels exactly.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h A : ℝ}

theorem chargeGreen_after_both (p i : Tor k) (a : Fin 3) :
    chargeGreen (m := k) (after a p) (after a i) = chargeGreen p i := by
  have he (j : Tor k) : after (n := side k) a 0 + j = after a j := by
    rw [add_comm, shift_after (m := k), add_zero]
  simpa only [he] using chargeGreen_translation p i (after a 0)

def forceField (h : ℝ) (u : Cube k → ℝ) (a : Fin 3) (p : Cube k) : ℝ :=
  ∑ i ∈ gridBall k h 3, electro (chargeGreen (m := k) i) a p * lap (n := side k) u i

theorem forceField_reciprocity (p i : Cube k) (a : Fin 3) :
    electro (chargeGreen (m := k) i) a p = -electro (chargeGreen (m := k) (after a p)) a i := by
  rw [electro, electro, chargeGreen_after_both, chargeGreen_symm (m := k) i p,
    chargeGreen_symm (m := k) i (after a p)]
  ring

theorem forceField_bound (hh : 0 < h) (hs : h ≤ 1 / 32) (ha : 0 < A)
    {u : Cube k → ℝ} (hu : ∀ i, ‖grid h i‖ < 5 → |u i| ≤ A ∧ |lap (n := side k) u i| ≤ A * h ^ 2)
    (a : Fin 3) (p : Cube k) : |forceField h u a p| ≤ 9 * A * h := by
  let v := electro (chargeGreen (m := k) (after a p)) a
  have hr : 32 ≤ 3 / h := (le_div_iff₀ hh).mpr (by linarith)
  have he : (∑ i ∈ gridBall k 1 (3 / h + 1), |v i|) ≤ 3 * (3 / h) := by
    simpa only [zero_add] using gridBall_flux hr (after (n := side k) a p) 0 a
  have hi : gridBall k h 3 ⊆ gridBall k 1 (3 / h + 1) := by
    intro i hi
    rw [mem_gridBall, norm_grid_rescale, abs_of_pos hh] at hi
    exact mem_gridBall.mpr (lt_add_of_lt_of_nonneg ((lt_div_iff₀' hh).mpr hi) zero_le_one)
  have hb := (Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ ↦ abs_nonneg _)).trans he
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ gridBall k h 3, |v i| * (A * h ^ 2) := by
      refine Finset.sum_le_sum fun i hi' ↦ ?_
      rw [abs_mul, forceField_reciprocity, abs_neg]
      exact mul_le_mul_of_nonneg_left (hu i (by linarith [mem_gridBall.mp hi'])).2 (abs_nonneg _)
    _ ≤ 3 * (3 / h) * (A * h ^ 2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp; ring

theorem lap_weighted_sum (s : Finset (Cube k)) (f : Cube k → Cube k → ℝ)
    (w : Cube k → ℝ) (p : Cube k) :
    lap (n := side k) (fun j ↦ ∑ i ∈ s, f i j * w i) p =
      ∑ i ∈ s, lap (n := side k) (f i) p * w i := by
  simp only [lap_centered, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem forceField_lap (h : ℝ) (u : Cube k → ℝ) (a : Fin 3) (p : Cube k) :
    lap (n := side k) (forceField h u a) p =
      ∑ i ∈ gridBall k h 3, (siteCharge (n := side k) i p - siteCharge i (after a p)) *
        lap (n := side k) u i := by
  have he : lap (n := side k) (forceField h u a) p =
      ∑ i ∈ gridBall k h 3, lap (electro (chargeGreen (m := k) i) a) p *
        lap (n := side k) u i := by
    exact lap_weighted_sum (gridBall k h 3) (fun i ↦ electro (chargeGreen (m := k) i) a)
      (lap (n := side k) u) p
  simp only [he, chargeGreen_field_equation]

theorem forceField_lap_near (hh : 0 < h) (hs : h ≤ 1 / 32) (hk : 4 ≤ (↑(k / 2) : ℝ) * h)
    (u : Cube k → ℝ) (a : Fin 3) (p : Cube k) (hp : ‖grid 1 p‖ < 1 / h) :
    lap (n := side k) (forceField h u a) p = lap (n := side k) (electro u a) p := by
  have hi : ‖grid h p‖ < 1 := by
    rw [norm_grid_rescale, abs_of_pos hh]
    exact (lt_div_iff₀' hh).mp hp
  have hd : grid h (after (n := side k) a p) = grid h p + h • axes a := by
    refine (grid_after_cases h p a).resolve_right fun he ↦ ?_
    have hu := PiLp.norm_apply_le (grid h p) a
    rw [Real.norm_eq_abs] at hu
    linarith [he.1, le_abs_self (grid h p a), grid_end_le k hh]
  have hv : ‖grid h (after (n := side k) a p)‖ < 3 := by
    rw [hd]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, axes.orthonormal.norm_eq_one]
    linarith
  have hp' : p ∈ gridBall k h 3 := mem_gridBall.mpr (by linarith)
  have hv' : after (n := side k) a p ∈ gridBall k h 3 := mem_gridBall.mpr hv
  rw [forceField_lap, lap_electro_component]
  simp [sub_mul, Finset.sum_sub_distrib, siteCharge_eq, hp', hv']

end SeedCore.V5.B8Delta
