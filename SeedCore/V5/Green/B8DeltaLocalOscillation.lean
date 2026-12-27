import SeedCore.V5.Green.B8DeltaLocalSlope

/-!
Translate the local estimate and sum it along three coordinate segments.
The resulting bound gains one power of the distance from the center,
which is essential when testing a singular source of zero mass.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ}

theorem grid_shift_norm_le (hh : 0 < h) (p i : Cube k) :
    ‖grid h (p - center k + i)‖ ≤ 2 * (‖grid h p‖ + ‖grid h i‖) := by
  let j := p - center k + i
  obtain ⟨a, ha⟩ := exists_large_coord (grid h j)
  have he := grid_shift_cases h p i a
  dsimp only at he
  have h₁ := PiLp.norm_apply_le (grid h i) a
  have h₂ := PiLp.norm_apply_le (grid h p) a
  have h₃ := grid_coord_half_period hh j a
  rw [Real.norm_eq_abs, abs_le] at h₁ h₂
  have h₄ := le_abs_self (grid h j a)
  have h₅ := neg_le_abs (grid h j a)
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [abs_le]
  unfold j at *
  rcases he with he | he | he <;> constructor <;> linarith

theorem local_oscillation :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 / 32 → 4 ≤ (↑(k / 2) : ℝ) * h →
      ∀ A : ℝ, 0 < A → ∀ u : Cube k → ℝ,
      (∀ i, ‖grid h i‖ < 24 → |u i| ≤ A ∧ |lap (n := side k) u i| ≤ A * h ^ 2) →
      ∀ i, ‖grid h i‖ ≤ 3 → |u i - u (center k)| ≤ B * A * ‖grid h i‖ := by
  obtain ⟨B, hb, hB⟩ := local_slope_center
  refine ⟨6 * B, by positivity, ?_⟩
  intro k h hh hs hk A ha u hu i hi
  have he (p : Cube k) (hp : inWindow 0 ‖grid h i‖ h p) (a : Fin 3) :
      |u p - u (after (n := side k) a p)| ≤ B * A * h := by
    obtain ⟨b, hb'⟩ := exists_large_coord (grid h p)
    have h₁ := hp b
    rw [PiLp.zero_apply, sub_zero] at h₁
    let v := fun j ↦ u (p - center k + j)
    have hv (j : Cube k) (hj : ‖grid h j‖ < 5) :
        |v j| ≤ A ∧ |lap (n := side k) v j| ≤ A * h ^ 2 := by
      unfold v
      rw [lap_shift]
      exact hu _ ((grid_shift_norm_le hh p j).trans_lt (by linarith))
    have ht := hB k h hh hs hk A ha v hv a
    simp only [electro, v, shift_after, sub_add_cancel, abs_neg] at ht
    rw [abs_sub_comm]
    exact ht
  have h₁ : inWindow 0 ‖grid h i‖ h i := inWindow_of_norm (by rw [sub_zero])
  have h₂ : inWindow 0 ‖grid h i‖ h (center k) :=
    inWindow_of_norm (by rw [sub_zero, grid_center, norm_zero]; exact norm_nonneg _)
  exact (window_oscillation hh (by positivity : 0 ≤ B * A) u he h₁ h₂).trans_eq (by ring)

end SeedCore.V5.B8Delta
