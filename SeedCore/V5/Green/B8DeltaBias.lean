import SeedCore.V5.Green.B8DeltaLocalError

/-!
Sharp weak asymptotic of the regularization, including the leading
coefficient for a test with nonzero Laplacian at the pole. Only continuous
compactly supported tests are needed for the potential difference.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set Metric Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

def biasScale (ε : ℝ) := ε ^ 2 * (-log ε)

def gapDensity (ε : ℝ) (x : R3) := (biasScale ε)⁻¹ * ‖greenReg ε x - green x‖

variable {ε R δ : ℝ}

theorem biasScale_pos (hε : 0 < ε) (hε' : ε < 1) : 0 < biasScale ε :=
  mul_pos (sq_pos_of_pos hε) (neg_pos.mpr (log_neg hε hε'))

theorem gapDensity_integrable (hε : 0 < ε) (R : ℝ) :
    IntegrableOn (gapDensity ε) (ball (0 : R3) R) volume :=
  (integrable_gap_ball hε R).const_mul _

theorem gapDensity_nonneg (hε : 0 < ε) (hε' : ε < 1) (x : R3) : 0 ≤ gapDensity ε x :=
  mul_nonneg (inv_nonneg.mpr (biasScale_pos hε hε').le) (norm_nonneg _)

theorem gapDensity_mass (hε : 0 < ε) (hε' : ε < 1) (hR : 0 < R) :
    (∫ x in ball (0 : R3) R, gapDensity ε x) =
      1 / 2 + (log (R + √(R ^ 2 + ε ^ 2)) - R / (R + √(R ^ 2 + ε ^ 2))) / 2 *
        (-log ε)⁻¹ := by
  have ht : R ^ 2 - R * √(R ^ 2 + ε ^ 2) = -(ε ^ 2) * (R / (R + √(R ^ 2 + ε ^ 2))) := by
    field_simp
    nlinarith [congrArg (fun t ↦ R * t) (sq_sqrt (by positivity : 0 ≤ R ^ 2 + ε ^ 2))]
  have hn := (log_neg hε hε').ne
  unfold gapDensity biasScale
  rw [integral_const_mul, integral_gap_ball hε hR, ht]
  field_simp
  ring

theorem tendsto_gapDensity_mass (hR : 0 < R) :
    Tendsto (fun ε ↦ ∫ x in ball (0 : R3) R, gapDensity ε x) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have he : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := (((he.pow 2).const_add (R ^ 2)).sqrt).const_add R
  have hz : R + √(R ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by positivity
  have hlog := (tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero).inv_tendsto_atTop
  have hu := ((((hp.log hz).sub ((tendsto_const_nhds (x := R)).div hp hz)).div_const 2).mul hlog).const_add
    (1 / 2 : ℝ)
  rw [mul_zero, add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds one_pos)] with ε hε hε'
  exact (gapDensity_mass hε hε' hR).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {φ : R3 → F}

omit [CompleteSpace F] in
theorem gapDensity_smul_integrable (hε : 0 < ε) (R : ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    IntegrableOn (fun x ↦ gapDensity ε x • φ x) (ball (0 : R3) R) volume := by
  have hi : Integrable (gapDensity ε) (volume.restrict (ball (0 : R3) R)) :=
    gapDensity_integrable hε R
  exact hi.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc

theorem gapDensity_oscillation (hε : 0 < ε) (hε' : ε < 1) (hr : δ ≤ R)
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {B η : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) (hη : 0 < η)
    (hδ : ∀ x ∈ ball (0 : R3) δ, ‖φ x - φ 0‖ ≤ η) :
    ‖(∫ x in ball (0 : R3) R, gapDensity ε x • φ x) -
      (∫ x in ball (0 : R3) R, gapDensity ε x) • φ 0‖ ≤
      (∫ x in ball (0 : R3) R, gapDensity ε x) * η +
        ((∫ x in ball (0 : R3) R, gapDensity ε x) -
         (∫ x in ball (0 : R3) δ, gapDensity ε x)) * (2 * B) := by
  let D := ball (0 : R3) δ
  have hi := gapDensity_integrable hε R
  have hm : MeasurableSet D := measurableSet_ball
  have hiD : IntegrableOn (D.indicator (gapDensity ε)) (ball (0 : R3) R) volume := hi.indicator hm
  have hi' : IntegrableOn (fun x ↦ gapDensity ε x - D.indicator (gapDensity ε) x)
      (ball (0 : R3) R) volume := hi.sub hiD
  rw [← integral_smul_const, ← integral_sub (gapDensity_smul_integrable hε R hφ hc)
    (hi.smul_const (φ 0))]
  refine (norm_integral_le_of_norm_le
    ((hi.mul_const η).fun_add (hi'.mul_const (2 * B))) ?_).trans_eq ?_
  · filter_upwards with x
    have hp := gapDensity_nonneg hε hε' x
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, sub_self, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hδ _ hx) hp
    · rw [indicator_of_notMem hx, sub_zero]
      refine le_add_of_nonneg_of_le (mul_nonneg hp hη.le) (mul_le_mul_of_nonneg_left ?_ hp)
      linarith [norm_sub_le (φ x) (φ 0), hB x, hB 0]
  · rw [integral_add (hi.mul_const η) (hi'.mul_const (2 * B)), integral_mul_const,
      integral_mul_const, integral_sub hi hiD, setIntegral_indicator hm,
      inter_eq_right.mpr (ball_subset_ball hr)]

theorem tendsto_gapDensity_smul (hR : 0 < R) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε ↦ ∫ x in ball (0 : R3) R, gapDensity ε x • φ x) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) • φ 0)) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ
  let u := fun ε ↦ ∫ x in ball (0 : R3) R, gapDensity ε x • φ x
  let v := fun ε ↦ (∫ x in ball (0 : R3) R, gapDensity ε x) • φ 0
  have hv : Tendsto v (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • φ 0)) :=
    (tendsto_gapDensity_mass hR).smul tendsto_const_nhds
  have hu : Tendsto (fun ε ↦ u ε - v ε) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    obtain ⟨d, hd, he⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := 0)) η hη
    let δ := min R d
    have hδ (x : R3) (hx : x ∈ ball (0 : R3) δ) : ‖φ x - φ 0‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (he ((mem_ball.mp hx).trans_le (min_le_right _ _))).le
    have ht := tendsto_gapDensity_mass hR
    have he' := (ht.mul_const η).add
      ((ht.sub (tendsto_gapDensity_mass (lt_min hR hd))).mul_const (2 * B))
    rw [sub_self, zero_mul, add_zero] at he'
    have hε := (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).eventually (gt_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, hε,
      he'.eventually (gt_mem_nhds (show (1 / 2 : ℝ) * η < η by linarith))] with ε h₁ h₂ h₃
    rw [dist_zero_right]
    exact (gapDensity_oscillation h₁ h₂ (min_le_left R d) hφ hc hB hη hδ).trans_lt h₃
  simpa only [sub_add_cancel, zero_add] using hu.add hv

/-- Sharp bias on every Banach-valued continuous compact test. -/
theorem greenReg_smul_bias (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε ↦ (biasScale ε)⁻¹ •
      ((∫ x, green x • φ x) - (∫ x, greenReg ε x • φ x))) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) • φ 0)) := by
  obtain ⟨R, hr, hs⟩ := compact_test_bound hc
  refine (tendsto_gapDensity_smul hr hφ hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hreg := (greenReg_contDiff hε).continuous.locallyIntegrable (μ := volume)
  have hi : Integrable (fun x ↦ greenReg ε x • φ x) volume :=
    hreg.integrable_smul_right_of_hasCompactSupport hφ hc
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    ← integral_sub (integrable_green_smul hφ hc) hi, ← integral_smul]
  · apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : R3)] with x hx
    rw [gapDensity, norm_sub_rev, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (greenReg_le_green ε hx)), mul_smul, sub_smul]
  · intro x hx
    rw [hs x (not_lt.mp (mt mem_ball_zero_iff.mpr hx)), smul_zero]

/-- Leading coefficient for the source error at full C² regularity. -/
theorem greenReg_weak_bias (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε ↦ (biasScale ε)⁻¹ • ((∫ x, greenReg ε x • (-(Δ φ x))) - φ 0))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • Δ φ 0)) := by
  have he := greenReg_smul_bias (laplacian_continuous hφ) (laplacian_compact hc)
  have hu := integral_green_neg_laplacian hφ hc
  simp only [smul_neg, integral_neg] at hu ⊢
  refine he.congr' (Eventually.of_forall fun ε ↦ ?_)
  rw [← hu]
  congr 1
  abel

end SeedCore.V5.B8Delta
