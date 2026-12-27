import SeedCore.V5.Green.B8DeltaElectricGeometry

/-!
Inverse-square control on every periodic link, including the seam and
both ends of a singular edge. This also supplies an integrable majorant
after piecewise constant interpolation in physical coordinates.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ}

def electricBound := 12 * 128 ^ 2 + 16 * fieldConstant

theorem electricBound_pos : 0 < electricBound := by
  have hp := fieldConstant_pos
  unfold electricBound
  positivity

theorem pointGreen_electro_bound (i : Cube k) (a : Fin 3) :
    |electro (n := side k) (pointGreen k) a i| * (‖grid 1 i‖ + 2) ^ 2 ≤ electricBound := by
  have hp := fieldConstant_pos
  rcases le_or_gt 126 ‖grid 1 i‖ with hr | hr
  · obtain ⟨b, hb⟩ := exists_large_coord (grid 1 i)
    let R := (‖grid 1 i‖ + 2) / 4
    have hu : R + 1 ≤ |grid 1 i b| := by unfold R; linarith
    have hk : R ≤ (↑(k / 2) : ℝ) := by
      have hw : (k : ℝ) ≤ 2 * (↑(k / 2) : ℝ) + 1 := by exact_mod_cast
        (show k ≤ 2 * (k / 2) + 1 by omega)
      linarith [grid_coord_half_period one_pos i b]
    have hn : 32 ≤ R := by unfold R; linarith
    have he := field_interior hn hk hu a
    refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_
    have hR : 0 < R := by linarith
    rw [show ‖grid 1 i‖ + 2 = 4 * R by unfold R; ring]
    exact (le_of_eq (show fieldConstant / R ^ 2 * (4 * R) ^ 2 = 16 * fieldConstant by
      field_simp; ring)).trans (le_add_of_nonneg_left (by positivity))
  · have hb : |electro (n := side k) (pointGreen k) a i| ≤ 12 := by
      rw [electro, abs_neg]
      exact (abs_sub _ _).trans ((add_le_add (pointGreen_bound k _) (pointGreen_bound k i)).trans_eq
        (by norm_num))
    exact (mul_le_mul hb (pow_le_pow_left₀ (by positivity)
      (by linarith : ‖grid 1 i‖ + 2 ≤ 128) 2) (sq_nonneg _) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))

theorem electricLink_displacement (h : ℝ) (p q : Cube k) (a : Fin 3) :
    electricLink h p q a = electro (n := side k) (pointGreen k) a (displacement p q) / h ^ 2 := by
  have he : after (n := side k) a (displacement p q) =
      displacement p (after (n := side k) a q) := (shift_after _ _ _).symm
  rw [electricLink, electro, electro, he, pointGreen_displacement, pointGreen_displacement]

theorem electricLink_radial_bound (hh : 0 < h) (p q : Cube k) (a : Fin 3) :
    |electricLink h p q a| * (separation h p q + 2 * h) ^ 2 ≤ electricBound := by
  rw [electricLink_displacement, abs_div, abs_of_nonneg (sq_nonneg h), separation,
    norm_grid_rescale, abs_of_pos hh, show h * ‖grid 1 (displacement p q)‖ + 2 * h =
      h * (‖grid 1 (displacement p q)‖ + 2) by ring, mul_pow, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  exact pointGreen_electro_bound _ _

def electricVector (h : ℝ) (p q : Cube k) : R3 :=
  WithLp.toLp 2 fun a ↦ electricLink h p q a

theorem electricVector_radial_bound (hh : 0 < h) (p q : Cube k) :
    ‖electricVector h p q‖ * (separation h p q + 2 * h) ^ 2 ≤ 2 * electricBound := by
  obtain ⟨a, ha⟩ := exists_large_coord (electricVector h p q)
  refine (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (electricLink_radial_bound hh p q a) (by norm_num)

end SeedCore.V5.B8Delta
