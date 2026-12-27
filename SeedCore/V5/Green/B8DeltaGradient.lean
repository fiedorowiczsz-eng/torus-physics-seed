import SeedCore.V5.Green.B8DeltaTranslation
import SeedCore.V5.Green.B8DeltaInterior
import SeedCore.V5.Green.B8DeltaLocal

/-!
Inverse-square interior estimate for the actual electrostatic field.
The estimate is uniform in the period and covers all directions, including
the axes and the coordinate planes.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {R h ρ : ℝ}

theorem grid_origin_reflection (u v : Cube k) (he : u + v = center k + center k)
    (b : Fin 3) : |grid 1 u b| = |grid 1 v b| := by
  have ha := congrArg Fin.val (congrFun he b)
  have hu := (u b).isLt
  have hv := (v b).isLt
  simp only [Pi.add_apply, Fin.val_add_eq_ite, center] at ha
  have hs : (u b).val + (v b).val = k / 2 + k / 2 ∨ (u b).val = (v b).val := by
    split_ifs at ha <;> omega
  rcases hs with hs | hs
  · have hs' : ((u b).val : ℝ) + (v b).val = ↑(k / 2) + (↑(k / 2) : ℝ) := by exact_mod_cast hs
    have hu' : grid 1 u b = -grid 1 v b := by
      rw [grid_apply, grid_apply]
      linarith
    rw [hu', abs_neg]
  · rw [grid_apply, grid_apply, hs]

theorem grid_after_abs (i : Cube k) (a b : Fin 3) :
    |grid 1 i b| ≤ |grid 1 (after (n := side k) a i) b| + 1 := by
  by_cases hab : b = a
  · subst b
    rcases grid_after_cases 1 i a with he | ⟨hl, hr⟩
    · rw [he]
      have h := abs_sub (grid 1 i a + 1) 1
      rw [add_sub_cancel_right, abs_one] at h
      simpa [axes] using h
    · have h₁ : 0 ≤ (k : ℝ) - ↑(k / 2) :=
        sub_nonneg.mpr (by exact_mod_cast (show k / 2 ≤ k by omega))
      have h₂ : (k : ℝ) ≤ (↑(k / 2) : ℝ) + ↑(k / 2) + 1 := by
        exact_mod_cast (show k ≤ k / 2 + k / 2 + 1 by omega)
      rw [hl, hr, abs_neg, mul_one, mul_one, abs_of_nonneg h₁,
        abs_of_nonneg (Nat.cast_nonneg _)]
      linarith
  · have he : grid 1 (after (n := side k) a i) b = grid 1 i b := by
      simp only [grid_apply, after, Function.update_of_ne hab]
    rw [he]
    linarith

theorem field_harmonic_shift {y : Cube k} {b : Fin 3}
    (hy : R + 1 ≤ |grid 1 y b|) (a : Fin 3) (i : Cube k) (hi : ‖grid 1 i‖ < R) :
    lap (n := side k)
      (fun j ↦ electro (chargeGreen (m := k) (center k)) a (y - center k + j)) i = 0 := by
  have hb : |grid 1 i b| < R := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans_lt hi
  have hne (z : Cube k) (hz : R ≤ |grid 1 z b|) : z - center k + i ≠ center k := by
    intro he
    have hu : z + i = center k + center k := by
      calc
        _ = z - center k + i + center k := by abel
        _ = _ := by rw [he]
    rw [grid_origin_reflection z i hu b] at hz
    linarith
  have h₁ := hne y (by linarith)
  have h₂ : after (n := side k) a (y - center k + i) ≠ center k := by
    have hz : R ≤ |grid 1 (after (n := side k) a y) b| := by
      linarith [grid_after_abs y a b]
    have he : after (n := side k) a (y - center k + i) =
        after (n := side k) a y - center k + i := by
      rw [show y - center k + i = (i - center k) + y by abel,
        ← shift_after (m := k)]
      abel
    rw [he]
    exact hne _ hz
  rw [lap_shift, chargeGreen_field_equation, siteCharge_eq, siteCharge_eq,
    ite_eq_right h₁, ite_eq_right h₂, sub_zero]

def fieldConstant := 54 / barrierCharge

theorem fieldConstant_pos : 0 < fieldConstant := div_pos (by norm_num) barrierCharge_pos

theorem field_interior {y : Cube k} {b : Fin 3} (hR : 32 ≤ R) (hk : R ≤ (↑(k / 2) : ℝ))
    (hy : R + 1 ≤ |grid 1 y b|) (a : Fin 3) :
    |electro (chargeGreen (m := k) (center k)) a y| ≤ fieldConstant / R ^ 2 := by
  have hp : 0 < R := by linarith
  have he := discrete_interior hR hk _ (field_harmonic_shift hy a)
  rw [sub_add_cancel] at he
  have hu := he.trans (mul_le_mul_of_nonneg_right
    (gridBall_flux hR (center k) (y - center k) a) (by positivity))
  apply (mul_le_mul_iff_right₀ barrierCharge_pos).mp
  refine hu.trans_eq ?_
  unfold fieldConstant
  have hcharge := barrierCharge_pos
  field_simp
  ring

def scaledGreen (h : ℝ) (i : Cube k) := pointGreen k i / h

theorem grid_rescale (h : ℝ) (i : Cube k) (a : Fin 3) : grid h i a = h * grid 1 i a := by
  simp only [grid_apply, one_mul]

theorem scaledGreen_edge {i : Cube k} {b : Fin 3}
    (hh : 0 < h) (hr : 32 * h ≤ ρ) (hk : ρ ≤ (↑(k / 2) : ℝ) * h)
    (hi : ρ + h ≤ |grid h i b|) (a : Fin 3) :
    |scaledGreen h i - scaledGreen h (after (n := side k) a i)| ≤
      fieldConstant / ρ ^ 2 * h := by
  have hp : 0 < ρ := by linarith
  have h₁ : 32 ≤ ρ / h := (le_div_iff₀ hh).mpr hr
  have h₂ : ρ / h ≤ (↑(k / 2) : ℝ) := (div_le_iff₀ hh).mpr hk
  have h₃ : ρ / h + 1 ≤ |grid 1 i b| := by
    rw [grid_rescale, abs_mul, abs_of_pos hh] at hi
    rw [← le_sub_iff_add_le, div_le_iff₀ hh]
    linarith
  have he := field_interior h₁ h₂ h₃ a
  rw [electro, abs_neg, abs_sub_comm] at he
  rw [scaledGreen, scaledGreen, ← sub_div, abs_div, abs_of_pos hh]
  exact (div_le_div_of_nonneg_right he hh.le).trans_eq (by field_simp)

end SeedCore.V5.B8Delta
