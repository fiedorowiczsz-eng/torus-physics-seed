import SeedCore.V5.Green.B8RiemannLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Sharp exponent range in the frequency variable

The multiplier on the Brillouin zone belongs to Lᵖ exactly for p < 3/2
among positive finite exponents. The step functions converge in this range.
This statement concerns the frequency integrand, distinct from a spatial
norm for periodic solutions of the Poisson equation.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real ENNReal

def pole (ξ : Freq) : ℝ := 1 / ‖ξ‖ ^ 2

theorem pole_nonneg (ξ : Freq) : 0 ≤ pole ξ := by unfold pole; positivity

theorem pole_measurable : Measurable pole := by unfold pole; fun_prop

theorem pole_pow (ξ : Freq) (p : ℝ) :
    ‖pole ξ‖ ^ p = ‖ξ‖ ^ (-(2 * p)) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pole_nonneg ξ), pole, one_div,
    Real.inv_rpow (sq_nonneg _), Real.rpow_neg (norm_nonneg _), Real.rpow_mul (norm_nonneg _),
    Real.rpow_two]

theorem half_ball_subset_zone : Metric.ball (0 : Freq) (1 / 2) ⊆ zone := by
  intro ξ h
  refine mem_zone.mpr fun i => ?_
  have hi := (norm_le_pi_norm ξ i).trans_lt (mem_ball_zero_iff.mp h)
  rw [Real.norm_eq_abs, abs_lt] at hi
  exact ⟨by linarith, hi.2⟩

theorem pole_integrable_iff (p : ℝ) :
    IntegrableOn (fun ξ : Freq => ‖ξ‖ ^ (-(2 * p))) zone ↔ p < 3 / 2 := by
  have hd : Module.finrank ℝ Freq = 3 := by simp [Freq]
  constructor
  · intro h
    have hr := (integrableOn_fun_norm_addHaar volume (f := fun t => t ^ (-(2 * p)))).mp
      (h.mono_set half_ball_subset_zone)
    have hi : IntegrableOn (fun t : ℝ => t ^ (2 - 2 * p)) (Ioo 0 (1 / 2)) := by
      refine hr.congr_fun ?_ measurableSet_Ioo
      intro t ht
      simp only [hd, show 3 - 1 = (2 : ℕ) by decide, smul_eq_mul, ← Real.rpow_two,
        ← Real.rpow_add ht.1, sub_eq_add_neg]
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hi
    linarith
  · intro hp
    have hi : IntegrableOn (fun ξ : Freq => ‖ξ‖ ^ (-(2 * p))) (Metric.ball 0 1) := by
      refine integrableOn_ball_of_norm_le_rpow (by rw [hd]; norm_num)
        (α := 2 * p) (C := 1) (by rw [hd, Nat.cast_ofNat]; linarith) ?_ ?_
      · refine Eventually.of_forall fun ξ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
      · exact (measurable_id.norm.pow_const _).aestronglyMeasurable
    exact hi.mono_set fun _ h => mem_ball_zero_iff.mpr ((norm_le_half h).trans_lt (by norm_num))

variable {p : ℝ≥0∞}

theorem pole_memLp_iff (hp : p ≠ 0) (hf : p ≠ ∞) :
    MemLp pole p (volume.restrict zone) ↔ p.toReal < 3 / 2 := by
  rw [← integrable_norm_rpow_iff pole_measurable.aestronglyMeasurable hp hf]
  simp_rw [pole_pow]
  exact pole_integrable_iff _

theorem pole_le_mode (x : Site) {ξ : Freq} (hz : ξ ∈ zone) (h0 : ξ ≠ 0) :
    pole ξ ≤ 12 * π ^ 2 * ‖mode x ξ‖ := by
  have hn := norm_pos_iff.mpr h0
  rw [pole, mode_norm, ← mul_div_assoc, mul_one, div_le_div_iff₀ (sq_pos_of_pos hn)
    (symbol_pos hz h0), one_mul]
  refine (symbol_upper ξ).trans ?_
  have hs : (∑ i, ξ i ^ 2) ≤ ∑ _ : Fin 3, ‖ξ‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ π ^ 2)]

theorem envelope_twice_le_pole (ξ : Freq) : envelope ξ + envelope ξ ≤ pole ξ := by
  have he : envelope ξ = (1 / 4) * pole ξ := by unfold envelope pole; ring
  linarith [pole_nonneg ξ]

/-- Sharp integrability threshold, uniform in the displacement. -/
theorem mode_memLp_iff (x : Site) (hp : p ≠ 0) (hf : p ≠ ∞) :
    MemLp (mode x) p (volume.restrict zone) ↔ p.toReal < 3 / 2 := by
  rw [← pole_memLp_iff hp hf]
  constructor
  · intro h
    refine (h.norm.const_mul (12 * π ^ 2)).mono' pole_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_zone_nonzero] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (pole_nonneg _)]
    exact pole_le_mode x hξ.1 hξ.2
  · intro h
    refine h.mono' (mode_measurable x).aestronglyMeasurable ?_
    filter_upwards [ae_zone_nonzero] with ξ hξ
    linarith [mode_le_envelope x hξ.1 hξ.2, envelope_twice_le_pole ξ, norm_nonneg (mode x ξ)]

theorem interpolate_memLp (N : ℕ) (f : Freq → ℂ) (p : ℝ≥0∞) :
    MemLp (interpolate N f) p (volume.restrict zone) := by
  refine memLp_finsetSum _ fun k _ => memLp_indicator_const p
    (cell_measurable k).nullMeasurableSet _ (.inr ?_)
  rw [Measure.restrict_apply (cell_measurable k), inter_eq_self_of_subset_left (cell_subset_zone k)]
  exact cell_volume_finite k

theorem interpolate_power_tendsto (x : Site) {q : ℝ} (hq : 0 < q) (hl : q < 3 / 2) :
    Tendsto (fun N => ∫ ξ in zone, ‖interpolate N (mode x) ξ - mode x ξ‖ ^ q) atTop (𝓝 0) := by
  have h : Tendsto (fun N => ∫ ξ in zone, ‖interpolate N (mode x) ξ - mode x ξ‖ ^ q)
      atTop (𝓝 (∫ _ : Freq in zone, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖ξ‖ ^ (-(2 * q)))
      (Eventually.of_forall fun N => ?_) ?_ ((pole_integrable_iff q).mpr hl) ?_
    · have hm := ((interpolate_integrable N (mode x)).sub
        (mode_integrable x)).norm.aestronglyMeasurable
      exact (hm.aemeasurable.pow_const q).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with N hn
      filter_upwards [interpolate_mode_bound x hn, ae_zone_nonzero] with ξ hξ hz
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← pole_pow, Real.norm_eq_abs, abs_of_nonneg (pole_nonneg _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq.le
      exact (norm_sub_le _ _).trans ((add_le_add hξ (mode_le_envelope x hz.1 hz.2)).trans
        (envelope_twice_le_pole ξ))
    · filter_upwards [interpolate_mode_tendsto_ae x] with ξ hξ
      exact (tendsto_iff_norm_sub_tendsto_zero.mp hξ).rpow_const_nhds_zero hq
  simpa only [integral_zero] using h

/-- Convergence in the extended Lᵖ seminorm for every subcritical exponent. -/
theorem interpolate_tendsto_eLpNorm (x : Site) (hp : p ≠ 0) (hf : p ≠ ∞)
    (hl : p.toReal < 3 / 2) :
    Tendsto (fun N => eLpNorm (interpolate N (mode x) - mode x) p (volume.restrict zone))
      atTop (𝓝 0) := by
  have hq := ENNReal.toReal_pos hp hf
  have h := ENNReal.tendsto_ofReal
    ((interpolate_power_tendsto x hq hl).rpow_const_nhds_zero (inv_pos.mpr hq))
  rw [ENNReal.ofReal_zero] at h
  refine h.congr fun N => ?_
  exact (MemLp.eLpNorm_eq_integral_rpow_norm hp hf
    ((interpolate_memLp N (mode x) p).sub ((mode_memLp_iff x hp hf).mpr hl))).symm

/-- At and above the threshold even a single approximation has infinite
error in this frequency norm. -/
theorem interpolate_error_top (x : Site) (N : ℕ) (hp : p ≠ 0) (hf : p ≠ ∞)
    (hl : 3 / 2 ≤ p.toReal) :
    eLpNorm (interpolate N (mode x) - mode x) p (volume.restrict zone) = ∞ := by
  by_contra hn
  have hi := interpolate_memLp N (mode x) p
  have hd : MemLp (interpolate N (mode x) - mode x) p (volume.restrict zone) :=
    memLp_iff.mpr (lt_top_iff_ne_top.mpr hn)
  have hm := hi.sub hd
  rw [sub_sub_cancel] at hm
  exact hl.not_gt ((mode_memLp_iff x hp hf).mp hm)

theorem interpolate_error_L2_top (x : Site) (N : ℕ) :
    eLpNorm (interpolate N (mode x) - mode x) 2 (volume.restrict zone) = ∞ :=
  interpolate_error_top x N (by norm_num) (by norm_num) (by norm_num)

theorem interpolate_error_Linfty_top (x : Site) (N : ℕ) :
    eLpNorm (interpolate N (mode x) - mode x) ∞ (volume.restrict zone) = ∞ := by
  by_contra hn
  let : IsFiniteMeasure (volume.restrict zone) :=
    isFiniteMeasure_restrict.mpr (by rw [zone_volume]; simp)
  have he := (memLp_iff.mpr (lt_top_iff_ne_top.mpr hn)).mono_exponent
    (le_top : (2 : ℝ≥0∞) ≤ ∞)
  exact (memLp_iff.mp he).ne (interpolate_error_L2_top x N)

end SeedCore.V5.B8Riemann

end
