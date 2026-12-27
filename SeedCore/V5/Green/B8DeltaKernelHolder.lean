import SeedCore.V5.Green.B8DeltaShiftEnergy
import SeedCore.V5.Green.B8DeltaResponseShift
import SeedCore.V5.Green.B8DeltaSharpRate

/-!
The periodic inverse maps volume L² into Hölder continuous functions
of exponent one half. The constant works for every positive period.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real

namespace SeedCore.V5.B8Delta

variable {L B : ℝ} {v : R3}

theorem kernelVector_scale :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ‖kernelVector hL‖ ≤ B * √L := by
  obtain ⟨_, B, _, hb, hB⟩ := torusGridKernel_dist_sharp
  refine ⟨B, hb, ?_⟩
  intro L hL
  have he : (∑ i : Cube 0, pointGreen 0 i) = 0 := chargeGreen_zero_mean (m := 0) (center 0)
  rw [Finset.sum_eq_single (center 0)] at he
  · have hh : (memLp_torusGridKernel_all hL 0 2).toLp (torusGridKernel L 0) = 0 := by
      refine Lp.ext ((memLp_torusGridKernel_all hL 0 2).coeFn_toLp.trans
        (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 _).symm))
      filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with y hy
      obtain ⟨i, _, hi⟩ := periodField_node hL 0 hy
      rw [torusGridKernel, hi, scaledGreen, show i = center 0 by funext a; exact Fin.eq_zero _,
        he, zero_div]
      rfl
    have ht := (hB L hL 0).2
    rw [hh, dist_zero_left, show periodMesh L 0 = L by simp [periodMesh]] at ht
    exact ht
  · intro i _ hi
    exact (hi (by funext a; exact Fin.eq_zero _)).elim
  · simp

theorem kernelVector_shift_small (hL : 0 < L)
    (hu : ∀ x y, |unitRegular x - unitRegular y| ≤ B * ‖x - y‖) (hv : ‖v‖ ≤ L / 8) :
    ‖periodTranslate hL v (kernelVector hL) - kernelVector hL‖ ^ 2 ≤
      (9 / π + 2 * B ^ 2) * ‖v‖ := by
  let z := periodTranslate hL v (kernelVector hL) - kernelVector hL
  have hz : IntegrableOn (fun y ↦ z y ^ 2) (periodCell L) volume := (Lp.memLp z).integrable_sq
  have he : ⇑z =ᵐ[volume.restrict (periodCell L)] fun y ↦
      physicalKernel L (y + v) - physicalKernel L y :=
    (Lp.coeFn_sub _ _).trans ((kernelVector_translate_ae hL v).sub (kernelVector_ae hL))
  obtain ⟨hi, hb⟩ := green_shift_square v
  let c := 2 * (B * ‖v‖ / L ^ 2) ^ 2
  have hc : IntegrableOn (fun _ : R3 ↦ c) (periodCell L) volume :=
    periodCell_integrable hL continuous_const
  have hi' : IntegrableOn (fun y ↦ 2 * (green (y + v) - green y) ^ 2) (periodCell L) volume :=
    (hi.const_mul 2).restrict
  rw [periodL2_norm_sq]
  refine (integral_mono_ae hz (hi'.add hc) ?_).trans ?_
  · filter_upwards [he, ae_restrict_mem (measurableSet_periodCell L)] with y hy hy'
    rw [hy]
    exact physicalKernel_shift hL hu hy' hv
  · simp only [Pi.add_apply]
    rw [integral_add hi' hc, integral_const_mul, setIntegral_const, measureReal_def,
      volume_periodCell, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le, smul_eq_mul]
    have ht := (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (s := periodCell L)).trans hb
    have hc' : L ^ 3 * c ≤ 2 * B ^ 2 * ‖v‖ := by
      unfold c
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (show ‖v‖ ≤ L by linarith)
        (show 0 ≤ B ^ 2 * ‖v‖ by positivity)]
    have he9 : 9 / π * ‖v‖ = 2 * (9 / (2 * π) * ‖v‖) := by ring
    linarith

theorem kernelVector_holder :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ v : R3,
      ‖periodTranslate hL v (kernelVector hL) - kernelVector hL‖ ≤ C * √‖v‖ := by
  obtain ⟨A, ha, hA⟩ := kernelVector_scale
  obtain ⟨B, _, hB⟩ := unitRegular_lipschitz
  let D := 9 / π + 2 * B ^ 2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨√(D + 32 * A ^ 2), by positivity, ?_⟩
  intro L hL v
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg _)]
  by_cases hv : ‖v‖ ≤ L / 8
  · exact (kernelVector_shift_small hL hB hv).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  · have ht := norm_sub_le (periodTranslate hL v (kernelVector hL)) (kernelVector hL)
    rw [LinearIsometry.norm_map, ← two_mul] at ht
    refine (pow_le_pow_left₀ (norm_nonneg _) (ht.trans
      (mul_le_mul_of_nonneg_left (hA L hL) (by norm_num))) 2).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hL.le]
    nlinarith [mul_le_mul_of_nonneg_left (show L ≤ 8 * ‖v‖ by linarith) (sq_nonneg A),
      mul_nonneg hd.le (norm_nonneg v)]

theorem torusInverseL2_holder :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ z : periodL2 L, ∀ x y : R3,
      |torusInverseL2 hL z x - torusInverseL2 hL z y| ≤ C * √‖x - y‖ * ‖z‖ := by
  obtain ⟨C, hc, hC⟩ := kernelVector_holder
  refine ⟨C, hc, ?_⟩
  intro L hL z x y
  have he := torusInverseL2_difference hL z y (x - y)
  rw [add_sub_cancel] at he
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_right ((hC L hL _).trans_eq (by rw [norm_neg])) (norm_nonneg _)

end SeedCore.V5.B8Delta
