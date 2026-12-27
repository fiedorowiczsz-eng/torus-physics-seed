import SeedCore.V5.Green.B8DeltaNewton
import SeedCore.V5.Green.B8DeltaGrid

/-!
Decay of the Newton potential and its first derivatives, with constants
depending only on the test. The cancellation used for the derivative is
the vanishing integral of a derivative of a compactly supported function.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter

namespace SeedCore.V5.B8Delta

variable {x y : R3} {B R : ℝ} {f : R3 → ℝ}

theorem green_far (hr : 0 < R) (hx : R ≤ ‖x‖) (hy : 2 * ‖y‖ ≤ R) :
    |green (y - x)| ≤ 1 / (2 * π * R) := by
  rw [abs_of_nonneg (green_nonneg _), green, norm_sub_rev]
  apply one_div_le_one_div_of_le (by positivity)
  have he : R ≤ 2 * ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  linarith [mul_le_mul_of_nonneg_left he pi_pos.le]

theorem green_far_diff (hr : 0 < R) (hx : R ≤ ‖x‖) (hB : 2 * B ≤ R) (hy : ‖y‖ ≤ B) :
    |green (y - x) - green x| ≤ B / (2 * π * R ^ 2) := by
  have ha : R / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hu : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) ha
  have hv := hr.trans_le hx
  have hb : |‖x‖ - ‖x - y‖| ≤ B := by
    have he := abs_norm_sub_norm_le x (x - y)
    rw [sub_sub_cancel] at he
    exact he.trans hy
  rw [green, green, norm_sub_rev, show
    1 / (4 * π * ‖x - y‖) - 1 / (4 * π * ‖x‖) =
    (‖x‖ - ‖x - y‖) / (4 * π * ‖x - y‖ * ‖x‖) by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < 4 * π * ‖x - y‖ * ‖x‖)]
  have he : 2 * π * R ^ 2 ≤ 4 * π * ‖x - y‖ * ‖x‖ := by
    rw [show 2 * π * R ^ 2 = 4 * π * (R / 2) * R by ring]
    gcongr
  exact div_le_div₀ ((norm_nonneg y).trans hy) hb (by positivity) he

theorem integral_along_zero (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : R3) :
    (∫ y, along v f y) = 0 := by
  have h := integral_smul_along (μ := volume) (f := fun _ ↦ (1 : ℝ))
    contDiff_const hf hc v
  simpa [along] using h

theorem newton_far (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ y, B ≤ ‖y‖ → f y = 0) (hr : 0 < R) (hB : 2 * B ≤ R) (hx : R ≤ ‖x‖) :
    |newton f x| ≤ ((∫ y, ‖f y‖) / (2 * π)) / R := by
  rw [newton_eq, ← Real.norm_eq_abs]
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hc
  refine (norm_integral_le_of_norm_le (hi.norm.const_mul (1 / (2 * π * R))) ?_).trans_eq ?_
  · filter_upwards with y
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hy : B ≤ ‖y‖
    · simp [hs _ hy]
    exact mul_le_mul_of_nonneg_right (green_far hr hx (by linarith)) (norm_nonneg _)
  · rw [integral_const_mul]
    ring

theorem along_newton_far (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : ∀ y, B ≤ ‖y‖ → fderiv ℝ f y = 0)
    (hr : 0 < R) (hB : 2 * B ≤ R) (hx : R ≤ ‖x‖) (v : R3) (hv : ‖v‖ = 1) :
    |along v (newton f) x| ≤ (B * (∫ y, ‖fderiv ℝ f y‖) / (2 * π)) / R ^ 2 := by
  have h₁ := along_continuous hf v
  have h₂ := along_compact hc v
  have hi : Integrable (fderiv ℝ f) volume :=
    (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have he : along v (newton f) x = ∫ y, (green (y - x) - green x) * along v f y := by
    rw [along_newton hf hc, newton_eq]
    simp only [sub_mul, smul_eq_mul]
    have h₃ : Integrable (fun y ↦ green (y - x) * along v f y) volume :=
      integrable_green_shift_smul x h₁ h₂
    rw [integral_sub h₃ ((h₁.integrable_of_hasCompactSupport h₂).const_mul (green x)),
      integral_const_mul, integral_along_zero hf hc, mul_zero, sub_zero]
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.norm.const_mul (B / (2 * π * R ^ 2))) ?_).trans_eq ?_
  · filter_upwards with y
    by_cases hy : B ≤ ‖y‖
    · simp [along, hs _ hy]
    have hv' := (fderiv ℝ f y).le_opNorm v
    rw [hv, mul_one] at hv'
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (green_far_diff hr hx hB (not_le.mp hy).le) hv' (norm_nonneg _)
      (div_nonneg ((norm_nonneg _).trans (not_le.mp hy).le) (by positivity))
  · rw [integral_const_mul]
    ring

/-- B controls support and M controls both far-field bounds. -/
theorem newton_decay (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ B M : ℝ, 0 < B ∧ 0 ≤ M ∧ (∀ y, B ≤ ‖y‖ → f y = 0) ∧
      ∀ R : ℝ, 2 * B ≤ R → ∀ x : R3, R ≤ ‖x‖ →
        |newton f x| ≤ M / R ∧
          ∀ v : R3, ‖v‖ = 1 → |along v (newton f) x| ≤ M / R ^ 2 := by
  obtain ⟨B₁, hb₁, hs₁⟩ := compact_test_bound hc
  obtain ⟨B₂, _, hs₂⟩ := compact_test_bound (hc.fderiv ℝ)
  let B := max B₁ B₂
  let M₁ := (∫ y, ‖f y‖) / (2 * π)
  let M₂ := B * (∫ y, ‖fderiv ℝ f y‖) / (2 * π)
  have hb : 0 < B := hb₁.trans_le (le_max_left _ _)
  have hs : ∀ y, B ≤ ‖y‖ → f y = 0 :=
    fun y hy ↦ hs₁ y ((le_max_left _ _).trans hy)
  have hs' : ∀ y, B ≤ ‖y‖ → fderiv ℝ f y = 0 :=
    fun y hy ↦ hs₂ y ((le_max_right _ _).trans hy)
  refine ⟨B, max M₁ M₂, hb, le_trans ?_ (le_max_left M₁ _), hs, ?_⟩
  · exact div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
  intro R hR x hx
  have hr : 0 < R := by linarith
  exact ⟨(newton_far hf.continuous hc hs hr hR hx).trans
      (div_le_div_of_nonneg_right (le_max_left M₁ M₂) hr.le),
    fun v hv ↦ (along_newton_far hf hc hs' hr hR hx v hv).trans
      (div_le_div_of_nonneg_right (le_max_right M₁ M₂) (sq_nonneg _))⟩

end SeedCore.V5.B8Delta
