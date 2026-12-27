import SeedCore.V5.Green.B8DeltaIntegerSlope

/-!
A scale-local estimate on a single integer edge, allowing a nonzero
right hand side of the discrete Poisson equation. The finite cube
used in the proof never enters the statement or the final constants.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

theorem integerStep_interior :
    ∃ B : ℝ, 0 < B ∧ ∀ R A : ℝ, 0 < R → 0 < A → ∀ f : Z3 → ℝ, ∀ m : Z3, ∀ a : Fin 3,
      |f m| ≤ A → |f (m + integerAxis a)| ≤ A →
      (512 ≤ R → ∀ n : Z3, ‖integerPoint n‖ < R / 2 →
        |f (m + n)| ≤ A ∧ |integerLap f (m + n)| ≤ A / R ^ 2) →
      |integerStep a f m| ≤ B * A / R := by
  obtain ⟨B, hb, hB⟩ := local_slope_center
  refine ⟨1024 + 16 * B, by positivity, ?_⟩
  intro R A hr ha f m a hm hn hu
  rcases le_or_gt 512 R with hs | hs
  · obtain ⟨k, hk⟩ := exists_nat_gt (R + 10)
    let h := 16 / R
    have hh : 0 < h := by unfold h; positivity
    have h₁ : h ≤ 1 / 32 := (div_le_iff₀ hr).mpr (by linarith)
    have h₂ : 4 ≤ (↑(k / 2) : ℝ) * h := by
      have hw : (k : ℝ) ≤ 2 * (↑(k / 2) : ℝ) + 1 := by exact_mod_cast
        (show k ≤ 2 * (k / 2) + 1 by omega)
      rw [show h = 16 / R from rfl, ← mul_div_assoc, le_div_iff₀ hr]
      linarith
    let g := fun n ↦ f (m + n)
    have hv (i : Cube k) (hi : ‖grid h i‖ < 5) :
        |(g ∘ integerOffset) i| ≤ A ∧ |lap (n := side k) (g ∘ integerOffset) i| ≤ A * h ^ 2 := by
      rw [norm_grid_rescale, abs_of_pos hh, show h = 16 / R from rfl,
        div_mul_eq_mul_div, div_lt_iff₀ hr] at hi
      obtain ⟨he, ht⟩ := hu hs (integerOffset i) (by rw [integerPoint_offset]; linarith)
      refine ⟨he, ?_⟩
      rw [integerLap_restrict g i (by unfold width; linarith), integerLap_translate]
      refine ht.trans ?_
      rw [show h = 16 / R from rfl, div_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have he := hB k h hh h₁ h₂ A ha (g ∘ integerOffset) hv a
    have hx : integerOffset (after (n := side k) a (center k)) = integerAxis a := by
      rw [← integerNode_zero k, ← integerNode_after, integerOffset_node, zero_add]
      rw [integerPoint_add_axis, integerPoint_zero, zero_add, axes.orthonormal.norm_eq_one]
      linarith
    simp only [electro, Function.comp_apply, hx, integerOffset_center, g, add_zero, abs_neg] at he
    refine he.trans ?_
    rw [show h = 16 / R from rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  · rw [integerStep, le_div_iff₀ hr]
    exact (mul_le_mul (abs_sub _ _) hs.le hr.le (by positivity)).trans (by
      nlinarith [mul_nonneg hb ha.le])

end SeedCore.V5.B8Delta
