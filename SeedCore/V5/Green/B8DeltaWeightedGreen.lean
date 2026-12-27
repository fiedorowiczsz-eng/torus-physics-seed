import SeedCore.V5.Green.B8DeltaWeight
import SeedCore.V5.Green.B8DeltaUnitRegular

/-!
Test the defect against the potential with a constant subtracted. Near
the pole of the defect, an inverse-square gradient controls the change.
Near the observer we retain the distance to the observer in the bound.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge

namespace SeedCore.V5.B8Delta

variable {h : ℝ} {k : ℕ}

theorem pointGreen_site_bound (hh : 0 < h) (p : Cube k) :
    |pointGreen k p| ≤ greenConstant * h / siteRadius h p := by
  have he := scaledGreen_radial_bound hh p
  rw [scaledGreen, abs_div, abs_of_pos hh, div_mul_eq_mul_div, div_le_iff₀ hh] at he
  rw [le_div_iff₀ (siteRadius_pos hh p)]
  exact (mul_le_mul_of_nonneg_left (by unfold siteRadius; linarith) (abs_nonneg _)).trans he

theorem chargeGreen_site_bound (hh : 0 < h) (p i : Cube k) :
    |chargeGreen (m := k) p i| ≤ greenConstant * h / siteRadius h (displacement p i) := by
  have he := pointGreen_site_bound hh (displacement p i)
  rw [pointGreen_displacement] at he
  exact he

theorem chargeGreen_site_edge (hh : 0 < h) (p i : Cube k) (a : Fin 3)
    {ρ : ℝ} (hr : 32 * h ≤ ρ) (hk : ρ ≤ (↑(k / 2) : ℝ) * h)
    (hi : 2 * (ρ + h) ≤ ‖grid h (displacement p i)‖) :
    |chargeGreen (m := k) p i - chargeGreen (m := k) p (after a i)| ≤
      (fieldConstant / ρ ^ 2 * h) * h := by
  obtain ⟨b, hb⟩ := exists_large_coord (grid h (displacement p i))
  have he := scaledGreen_edge (i := displacement p i) (b := b) hh hr hk (by linarith) a
  have hd : after (n := side k) a (displacement p i) =
      displacement p (after (n := side k) a i) := (shift_after (center k - p) i a).symm
  rw [hd, scaledGreen, scaledGreen, pointGreen_displacement, pointGreen_displacement,
    ← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh] at he
  exact he

theorem chargeGreen_near_change (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1)
    (hs : h ≤ 1 / 8) (p i : Cube k) (hi : 1024 * siteRadius h i ≤ siteRadius h p) :
    |chargeGreen (m := k) p i - chargeGreen (m := k) p (center k)| * siteRadius h p ^ 2 ≤
      6 * 16 ^ 2 * fieldConstant * h * siteRadius h i := by
  let ρ := siteRadius h p / 16
  have hp := siteRadius_pos hh p
  have ht := siteRadius_pos hh i
  have hd : h ≤ siteRadius h i := le_add_of_nonneg_left (norm_nonneg _)
  have hr : 32 * h ≤ ρ := by unfold ρ; linarith
  have hk : ρ ≤ (↑(k / 2) : ℝ) * h := by
    have hu : (k : ℝ) + 1 ≤ 2 * (↑(k / 2) : ℝ) + 2 := by
      exact_mod_cast (show k + 1 ≤ 2 * (k / 2) + 2 by omega)
    unfold ρ siteRadius
    linarith [mul_le_mul_of_nonneg_right hu hh.le, unit_grid_norm hh hw p]
  have h₁ : inWindow 0 (siteRadius h i) h i :=
    inWindow_of_norm (by rw [sub_zero]; exact le_add_of_nonneg_right hh.le)
  have h₂ : inWindow 0 (siteRadius h i) h (center k) :=
    inWindow_of_norm (by rw [grid_center, sub_zero, norm_zero]; exact ht.le)
  have hu (w : Cube k) (hw' : inWindow 0 (siteRadius h i) h w) (a : Fin 3) :
      |chargeGreen (m := k) p w - chargeGreen (m := k) p (after a w)| ≤
        (fieldConstant / ρ ^ 2 * h) * h := by
    obtain ⟨b, hb⟩ := exists_large_coord (grid h w)
    have hc := hw' b
    rw [PiLp.zero_apply, sub_zero] at hc
    apply chargeGreen_site_edge hh p w a hr hk
    have he := grid_displacement_control hh p w
    have hh' : siteRadius h p = ‖grid h p‖ + h := rfl
    unfold ρ
    linarith
  have he := window_oscillation hh (mul_nonneg (div_nonneg fieldConstant_pos.le (sq_nonneg _))
    hh.le) (chargeGreen (m := k) p) hu h₁ h₂
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  unfold ρ
  field_simp

def changeConstant := 6 * 16 ^ 2 * fieldConstant + 1024 ^ 2 * greenConstant

theorem changeConstant_pos : 0 < changeConstant := by
  have hg := greenConstant_pos
  have hf := fieldConstant_pos
  unfold changeConstant
  positivity

theorem chargeGreen_weighted_change (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1)
    (hs : h ≤ 1 / 8) (p i : Cube k) :
    |chargeGreen (m := k) p i - chargeGreen (m := k) p (center k)| * siteRadius h p ^ 2 ≤
      changeConstant * h *
        (siteRadius h i + siteRadius h i ^ 2 / siteRadius h (displacement p i)) := by
  have hp := siteRadius_pos hh p
  have hi := siteRadius_pos hh i
  have hd := siteRadius_pos hh (displacement p i)
  have hg := greenConstant_pos
  have hf := fieldConstant_pos
  by_cases hu : 1024 * siteRadius h i ≤ siteRadius h p
  · refine (chargeGreen_near_change hh hw hs p i hu).trans ?_
    unfold changeConstant
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
  have ht : siteRadius h p ≤ 1024 * siteRadius h i := le_of_not_ge hu
  have h₁ := chargeGreen_site_bound hh p i
  have h₂ : |chargeGreen (m := k) p (center k)| ≤ greenConstant * h / siteRadius h p := by
    rw [chargeGreen_symm]
    exact pointGreen_site_bound hh p
  have h₃ : 1024 ^ 2 * greenConstant ≤ changeConstant := le_add_of_nonneg_left (by positivity)
  have h₄ : 1024 * greenConstant ≤ changeConstant := by linarith
  calc
    _ ≤ (greenConstant * h / siteRadius h (displacement p i) +
        greenConstant * h / siteRadius h p) * siteRadius h p ^ 2 :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂)) (sq_nonneg _)
    _ = greenConstant * h * siteRadius h p ^ 2 / siteRadius h (displacement p i) +
        greenConstant * h * siteRadius h p := by field_simp
    _ ≤ greenConstant * h * (1024 * siteRadius h i) ^ 2 / siteRadius h (displacement p i) +
        greenConstant * h * (1024 * siteRadius h i) := by gcongr
    _ = 1024 * greenConstant * h * siteRadius h i +
        1024 ^ 2 * greenConstant * h * (siteRadius h i ^ 2 / siteRadius h (displacement p i)) := by ring
    _ ≤ _ := by
      rw [mul_add (changeConstant * h)]
      gcongr

end SeedCore.V5.B8Delta
