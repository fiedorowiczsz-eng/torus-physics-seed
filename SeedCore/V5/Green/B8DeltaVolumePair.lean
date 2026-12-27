import SeedCore.V5.Green.B8DeltaUniformRate
import SeedCore.V5.Green.B8DeltaTorusExpansion
import SeedCore.V5.Green.B8DeltaTorusExpand

/-!
Comparison of the two continuous potentials. The limiting charge and
second moment refer to the original density, before removal of any
volume mean. A compact support assumption prevents period aliasing.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R B C : ℝ} {x : R3} {f g : R3 → ℝ}

theorem torusPotential_unwrap (hL : 0 < L) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (hf : Continuous f) (hx : R + ‖x‖ < L / 2) :
    torusPotential L (f ∘ wrap L) x = ∫ y, torusGreen L y * f (y + x) := by
  have hr : R < L / 2 := by linarith [norm_nonneg x]
  have hc : Continuous (f ∘ wrap L) :=
    (periodize_contDiff (n := 0) hL hr (support_coords hs) (contDiff_zero.mpr hf)).continuous
  rw [torusPotential_formula hL hc]
  calc
    _ = ∫ y in periodCell L, torusGreen L y * f (y + x) := by
      refine setIntegral_congr_fun (measurableSet_periodCell _) fun y hy ↦ ?_
      have he (a : Fin 3) : |(y + x) a| < L - R := by
        have ha := mem_periodCell.mp hy a
        have hb : |y a| ≤ L / 2 := abs_le.mpr ⟨ha.1, ha.2.le⟩
        have hu := PiLp.norm_apply_le x a
        rw [Real.norm_eq_abs] at hu
        rw [PiLp.add_apply]
        exact (abs_add_le _ _).trans_lt (by linarith)
      rw [Function.comp_apply, periodize_eq hL hr (support_coords hs) he]
    _ = _ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
      rw [torusGreen_outside hL hy, zero_mul]

theorem volume_pair_bound (hL : 0 < L) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (hf : Continuous f) (hc : HasCompactSupport f) (hx : R + ‖x‖ ≤ L / 8)
    (hg : Continuous g) (he : ∀ y : R3, y ≠ 0 → ‖y‖ < R + ‖x‖ →
      |torusGreen L y - green y - g y| ≤ C) :
    |torusPotential L (f ∘ wrap L) x - newton f x - (∫ y, g y * f (y + x))| ≤
      C * ∫ y, ‖f y‖ := by
  have hk : HasCompactSupport (fun y ↦ f (y + x)) := hc.comp_homeomorph (Homeomorph.addRight x)
  have hd : Continuous (fun y ↦ f (y + x)) := hf.comp (continuous_id.add continuous_const)
  have hi : Integrable (fun y ↦ torusGreen L y * f (y + x)) volume :=
    (torusGreen_extension_integrable hL).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hd hk
  have hj : Integrable (fun y ↦ green y * f (y + x)) volume := integrable_green_smul hd hk
  have hu : Integrable (fun y ↦ g y * f (y + x)) volume := integrable_smul_test hg hd hk
  have hi' : Integrable (fun y ↦ torusGreen L y * f (y + x) - green y * f (y + x)) volume :=
    hi.sub hj
  rw [torusPotential_unwrap hL hs hf (by linarith : R + ‖x‖ < L / 2), newton_translate,
    ← integral_sub hi hj, ← integral_sub hi' hu, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hd.integrable_of_hasCompactSupport hk (μ := volume)).norm.const_mul C) ?_).trans_eq ?_
  · filter_upwards [volume.ae_ne (0 : R3)] with y hy
    rw [← sub_mul, ← sub_mul, norm_mul, Real.norm_eq_abs]
    by_cases hz : R ≤ ‖y + x‖
    · simp [hs _ hz]
    have hb := norm_sub_norm_le y (-x)
    rw [norm_neg, sub_neg_eq_add] at hb
    exact mul_le_mul_of_nonneg_right (he y hy (by linarith)) (norm_nonneg _)
  · rw [integral_const_mul, integral_add_right_eq_self (fun y ↦ ‖f y‖)]

theorem torusPotential_volume_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 0 < L → ∀ f : R3 → ℝ, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, (∀ y, R ≤ ‖y‖ → f y = 0) → ∀ x : R3, R + ‖x‖ ≤ L / 8 →
      |torusPotential L (f ∘ wrap L) x - newton f x| ≤ B / L * ∫ y, ‖f y‖ := by
  obtain ⟨B, hb⟩ := (poleRemainder_periodic one_pos).uniform_bound one_pos
    (poleRemainder_contDiff one_pos).continuous
  refine ⟨B, (norm_nonneg _).trans (hb 0), ?_⟩
  intro L hL f hf hc R hs x hx
  have he (y : R3) (hy : y ≠ 0) (hn : ‖y‖ < R + ‖x‖) :
      |torusGreen L y - green y - 0| ≤ B / L := by
    rw [sub_zero, torusGreen_volume_formula hL (hn.trans_le hx) hy, abs_div, abs_of_pos hL,
      ← Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (hb _) hL.le
  simpa only [zero_mul, integral_zero, sub_zero] using
    volume_pair_bound hL hs hf hc hx (g := fun _ ↦ 0) continuous_const he

def secondMoment (f : R3 → ℝ) (x : R3) := ∫ y, ‖y - x‖ ^ 2 * f y

def volumeCorrection (L : ℝ) (f : R3 → ℝ) (x : R3) :=
  robinConstant / L * (∫ y, f y) + secondMoment f x / (6 * L ^ 3)

theorem volumeCorrection_eq (L : ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (x : R3) :
    volumeCorrection L f x =
      ∫ y, (robinConstant / L + ‖y‖ ^ 2 / (6 * L ^ 3)) * f (y + x) := by
  have hk : HasCompactSupport (fun y ↦ f (y + x)) := hc.comp_homeomorph (Homeomorph.addRight x)
  have hd : Continuous (fun y ↦ f (y + x)) := hf.comp (continuous_id.add continuous_const)
  have hi : Integrable (fun y ↦ robinConstant / L * f (y + x)) volume :=
    integrable_smul_test continuous_const hd hk
  have hj : Integrable (fun y ↦ ‖y‖ ^ 2 / (6 * L ^ 3) * f (y + x)) volume :=
    integrable_smul_test (f := fun y : R3 ↦ ‖y‖ ^ 2 / (6 * L ^ 3)) (by fun_prop) hd hk
  have he : secondMoment f x = ∫ y, ‖y‖ ^ 2 * f (y + x) := by
    rw [secondMoment, ← integral_add_right_eq_self (fun y ↦ ‖y - x‖ ^ 2 * f y) x]
    simp only [add_sub_cancel_right]
  simp only [add_mul]
  rw [integral_add hi hj, integral_const_mul, integral_add_right_eq_self, volumeCorrection, he]
  simp only [div_mul_eq_mul_div, integral_div]

theorem torusPotential_volume_expansion :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 0 < L → ∀ f : R3 → ℝ, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, (∀ y, R ≤ ‖y‖ → f y = 0) → ∀ x : R3, R + ‖x‖ ≤ L / 8 →
      |torusPotential L (f ∘ wrap L) x - newton f x - volumeCorrection L f x| ≤
        B * (R + ‖x‖) ^ 4 / L ^ 5 * ∫ y, ‖f y‖ := by
  obtain ⟨B, hb, hu⟩ := torusGreen_volume_expansion
  refine ⟨B, hb, ?_⟩
  intro L hL f hf hc R hs x hx
  rw [volumeCorrection_eq _ hf hc]
  apply volume_pair_bound hL hs hf hc hx (by fun_prop)
  intro y hy hn
  rw [← sub_sub]
  exact (hu L hL y (hn.trans_le hx) hy).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn.le 4) hb) (by positivity))

end SeedCore.V5.B8Delta
