import SeedCore.V5.Green.B8DeltaElectricBand
import SeedCore.V5.Green.B8DeltaElectricStep
import SeedCore.V5.Green.B8DeltaElectricGeometry

/-!
The infinite-lattice Coulomb field at the midpoint of a unit edge.
The fourth-order inverse power in the remainder is uniform in direction
and extends to edges touching the source with a finite constant.
-/

set_option autoImplicit false

noncomputable section

open Real Filter

namespace SeedCore.V5.B8Delta

theorem infiniteGreen_abs_le (m : Z3) : |infiniteGreen m| ≤ 6 :=
  le_of_tendsto (finiteKernel_tendsto m).abs
    (Eventually.of_forall fun k ↦ pointGreen_bound k (integerNode k m))

theorem integerMid_field_bound (m : Z3) (a : Fin 3) :
    |coulombField (integerMid m a) a| ≤ 1 / π := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ _).trans ?_
  rw [coulombField_norm]
  have hn := integerMid_lower m a
  exact one_div_le_one_div_of_le Real.pi_pos
    (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hn 2) Real.pi_pos.le])

theorem axisDrop_coulomb_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m : Z3, ∀ a : Fin 3,
      |axisDrop a m - coulombField (integerMid m a) a| ≤ C / (‖integerPoint m‖ + 1) ^ 4 := by
  obtain ⟨D, hd, hD⟩ := axisDrop_green_bound
  obtain ⟨B, hb, hB⟩ := electric_centered_edge
  let A := 12 + 1 / π
  have ha : 0 < A := by unfold A; positivity
  refine ⟨D + B * 4 ^ 4 + A * 4 ^ 4, by positivity, ?_⟩
  intro m a
  have hr := (integerMid_compare m a).1
  have hp := integerMid_lower m a
  rcases le_or_gt 1 ‖integerMid m a‖ with hx | hx
  · have he := hB _ hx a
    rw [(integerMid_endpoints m a).1, (integerMid_endpoints m a).2] at he
    have hu : B / ‖integerMid m a‖ ^ 4 ≤ B * 4 ^ 4 / (‖integerPoint m‖ + 1) ^ 4 := by
      calc
        _ = B * 4 ^ 4 / (4 * ‖integerMid m a‖) ^ 4 := by rw [mul_pow]; ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hr 4)
    refine (abs_sub_le _ _ _).trans ((add_le_add (hD m a) (he.trans hu)).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have he : |axisDrop a m| ≤ 12 :=
      (abs_sub _ _).trans ((add_le_add (infiniteGreen_abs_le m)
        (infiniteGreen_abs_le (m + integerAxis a))).trans_eq (by norm_num))
    have hu : |axisDrop a m - coulombField (integerMid m a) a| ≤ A :=
      (abs_sub _ _).trans (add_le_add he (integerMid_field_bound m a))
    refine hu.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : ‖integerPoint m‖ + 1 ≤ 4) 4) ha.le).trans
      (le_add_of_nonneg_left (by positivity))

theorem axisDrop_scaled_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ p q : Cube k, ∀ a : Fin 3,
      |axisDrop a (dipoleOffset p q) / h ^ 2 - coulombField (edgeMid h p q a) a| ≤
        C * h ^ 2 / (separation h p q + h) ^ 4 := by
  obtain ⟨C, hc, hC⟩ := axisDrop_coulomb_bound
  refine ⟨C, hc, ?_⟩
  intro k h hh p q a
  rw [edgeMid_eq, coulombField_dilation hh, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg h),
    separation_eq hh, show h * ‖integerPoint (dipoleOffset p q)‖ + h =
      h * (‖integerPoint (dipoleOffset p q)‖ + 1) by ring]
  refine (div_le_div_of_nonneg_right (hC (dipoleOffset p q) a) (sq_nonneg h)).trans_eq ?_
  field_simp

end SeedCore.V5.B8Delta
