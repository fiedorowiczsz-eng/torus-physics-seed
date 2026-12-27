import SeedCore.V5.Green.B8DeltaKernelHolder
import SeedCore.V5.Green.B8DeltaTorusThreshold

/-!
The second difference of the Green kernel keeps a pole. Its square
has a definite mass in a ball small compared with the displacement.
These bounds hold at every physical scale.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Metric Filter

namespace SeedCore.V5.B8Delta

variable {L A : ℝ} {y v : R3}

theorem physicalKernel_window :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ L : ℝ, 0 < L → ∀ y : R3, y ≠ 0 → A * ‖y‖ < L →
      green y ≤ 2 * physicalKernel L y ∧ 2 * physicalKernel L y ≤ 3 * green y := by
  obtain ⟨A, hA, hu⟩ := torusGreen_window (by positivity : 0 < 1 / (8 * π))
  refine ⟨A, hA, ?_⟩
  intro L hL y hn hs
  have he := abs_le.mp (hu L y hn hs)
  rw [physicalKernel_eq hL (mem_period_window hA hs) hn,
    show green y = (1 / (4 * π)) / ‖y‖ by unfold green; ring,
    div_le_iff₀ (norm_pos_iff.mpr hn), ← mul_div_assoc, le_div_iff₀ (norm_pos_iff.mpr hn)]
  constructor <;> linarith [show (1 : ℝ) / (4 * π) = 2 * (1 / (8 * π)) by ring]

theorem physicalKernel_midpoint_lower (hA : 2 ≤ A)
    (hu : ∀ z : R3, z ≠ 0 → A * ‖z‖ < L →
      green z ≤ 2 * physicalKernel L z ∧ 2 * physicalKernel L z ≤ 3 * green z)
    (hs : 2 * A * ‖v‖ < L) (hy : ‖y‖ < ‖v‖ / 8) (hn : y ≠ 0) :
    green y / 2 ≤ midpointDefect (physicalKernel L) y v := by
  have ha : 0 < A := by linarith
  have hsmall {z : R3} (hz : ‖z‖ ≤ 2 * ‖v‖) : A * ‖z‖ < L :=
    (mul_le_mul_of_nonneg_left hz ha.le).trans_lt (by linarith)
  have he := (hu y hn (hsmall (by linarith [norm_nonneg v]))).1
  have hshift (w : R3) (hw : ‖w‖ = ‖v‖) : 4 * physicalKernel L (y + w) ≤ green y := by
    have hl := norm_sub_le (y + w) y
    rw [add_sub_cancel_left, hw] at hl
    have hr : 6 * ‖y‖ ≤ ‖y + w‖ := by linarith [norm_nonneg y]
    have hp := norm_pos_iff.mpr hn
    have hq : 0 < ‖y + w‖ := by linarith
    have ht := (hu (y + w) (norm_pos_iff.mp hq) (hsmall (by
      linarith [norm_add_le y w]))).2
    have hb : 6 * green (y + w) ≤ green y := by
      unfold green
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hr pi_pos.le]
    linarith
  rw [midpointDefect, sub_eq_add_neg y v]
  linarith [hshift v rfl, hshift (-v) (norm_neg v)]

theorem kernelVector_midpoint_ae (hL : 0 < L) (v : R3) :
    ⇑(translateLap hL v (kernelVector hL)) =ᵐ[volume.restrict (periodCell L)]
      (fun y ↦ midpointDefect (physicalKernel L) y v) := by
  refine (Lp.coeFn_add _ _).trans ?_
  have he (w : R3) := (Lp.coeFn_sub _ _).trans
    ((kernelVector_ae hL).sub (kernelVector_translate_ae hL w))
  refine ((he v).add (he (-v))).trans ?_
  filter_upwards with y
  simp only [Pi.add_apply, Pi.sub_apply, midpointDefect, sub_eq_add_neg y v]

theorem kernelVector_midpoint_lower :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ v : R3, v ≠ 0 → 2 * A * ‖v‖ < L →
      √(‖v‖ / (128 * π)) ≤ ‖translateLap hL v (kernelVector hL)‖ := by
  obtain ⟨A, hA, hu⟩ := physicalKernel_window
  refine ⟨A, hA, ?_⟩
  intro L hL v hn hs
  let r := ‖v‖ / 8
  let J := translateLap hL v (kernelVector hL)
  have hv := norm_pos_iff.mpr hn
  have hr : 0 < r := by unfold r; positivity
  have ht : ball (0 : R3) r ⊆ periodCell L := by
    intro y hy
    refine mem_periodCell_of_abs_lt (mem_period_window hA ?_)
    have he := mem_ball_zero_iff.mp hy
    unfold r at he
    linarith [mul_le_mul_of_nonneg_left (show ‖y‖ ≤ 2 * ‖v‖ by linarith)
      (show 0 ≤ A by linarith)]
  have he := ae_restrict_of_ae_restrict_of_subset ht (kernelVector_midpoint_ae hL v)
  have hj : IntegrableOn (fun y ↦ J y ^ 2) (periodCell L) volume := (Lp.memLp J).integrable_sq
  have hg := ((memLp_green_ball_iff hr (p := 2) two_ne_zero ENNReal.ofNat_ne_top).mpr
    (by norm_num)).integrable_sq
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rw [periodL2_norm_sq]
  calc
    _ = ∫ y in ball (0 : R3) r, (1 / 4 : ℝ) * green y ^ 2 := by
      rw [integral_const_mul, integral_green_square_ball hr]
      unfold r
      ring
    _ ≤ ∫ y in ball (0 : R3) r, J y ^ 2 := by
      refine integral_mono_ae (hg.const_mul _) (hj.mono_set ht) ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet (ball (0 : R3) r) from
        measurableSet_ball), (volume.restrict (ball (0 : R3) r)).ae_ne (0 : R3), he]
        with y hy hn' he'
      change 1 / 4 * green y ^ 2 ≤ translateLap hL v (kernelVector hL) y ^ 2
      rw [he', show 1 / 4 * green y ^ 2 = (green y / 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (div_nonneg (green_nonneg _) (by norm_num))
        (physicalKernel_midpoint_lower hA (hu L hL) hs (mem_ball_zero_iff.mp hy) hn') 2
    _ ≤ _ := setIntegral_mono_set hj (Eventually.of_forall fun _ ↦ sq_nonneg _) ht.eventuallySubset

end SeedCore.V5.B8Delta
