import SeedCore.V5.Green.B8DeltaIntegrability
import SeedCore.V5.Green.B8DeltaWeak
import SeedCore.V5.Green.B8DeltaGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The exact local L¹ error of the Coulomb regularization. Its leading
behavior on every ball is ε² log(1/ε) / 2. This yields a quantitative
bound on weak tests that is stronger than the first moment bound.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set Metric Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {R r ε : ℝ}

def gapPrimitive (ε r : ℝ) :=
  (r ^ 2 - r * √(r ^ 2 + ε ^ 2) + ε ^ 2 * log (r + √(r ^ 2 + ε ^ 2))) / 2

theorem gapPrimitive_hasDerivAt (hε : 0 < ε) (hr : 0 ≤ r) :
    HasDerivAt (gapPrimitive ε) (r - r ^ 2 / √(r ^ 2 + ε ^ 2)) r := by
  have hp : 0 < r ^ 2 + ε ^ 2 := by positivity
  have ht := hasDerivAt_id' r
  have hs : HasDerivAt (fun t ↦ √(t ^ 2 + ε ^ 2)) (r / √(r ^ 2 + ε ^ 2)) r := by
    convert ((ht.fun_pow 2).add_const (ε ^ 2)).sqrt hp.ne' using 1
    norm_num
    ring
  have hl : HasDerivAt (fun t ↦ log (t + √(t ^ 2 + ε ^ 2)))
      (1 / √(r ^ 2 + ε ^ 2)) r := by
    have hx : r + √(r ^ 2 + ε ^ 2) ≠ 0 := by positivity
    convert (ht.add hs).log hx using 1
    change 1 / √(r ^ 2 + ε ^ 2) =
      (1 + r / √(r ^ 2 + ε ^ 2)) / (r + √(r ^ 2 + ε ^ 2))
    rw [eq_div_iff hx, mul_add, one_div_mul_cancel (by positivity), add_comm _ 1]
    ring
  unfold gapPrimitive
  convert (((ht.fun_pow 2).sub (ht.mul hs)).add (hl.const_mul (ε ^ 2))).div_const 2 using 1
  norm_num
  field_simp
  nlinarith [sq_sqrt hp.le]

theorem integrable_gap_ball (hε : 0 < ε) (R : ℝ) :
    IntegrableOn (fun x ↦ ‖greenReg ε x - green x‖) (ball (0 : R3) R) volume := by
  have he := ((greenReg_contDiff hε).continuous.locallyIntegrable (μ := volume)).sub
    green_locallyIntegrable
  exact ((he.integrableOn_isCompact (isCompact_closedBall (0 : R3) R)).mono_set
    ball_subset_closedBall).norm

theorem integral_gap_ball (hε : 0 < ε) (hR : 0 < R) :
    (∫ x in ball (0 : R3) R, ‖greenReg ε x - green x‖) =
      (R ^ 2 - R * √(R ^ 2 + ε ^ 2) +
        ε ^ 2 * (log (R + √(R ^ 2 + ε ^ 2)) - log ε)) / 2 := by
  let f := fun r : ℝ ↦ 1 / (4 * π * r) - 1 / (4 * π * √(r ^ 2 + ε ^ 2))
  let g := fun r : ℝ ↦ r - r ^ 2 / √(r ^ 2 + ε ^ 2)
  have hc : Continuous g := by
    unfold g
    exact continuous_id.sub ((continuous_id.pow 2).div (by fun_prop) (by intro x; positivity))
  have hd : (∫ r in (0 : ℝ)..R, g r) = gapPrimitive ε R - gapPrimitive ε 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hc.intervalIntegrable _ _)
    intro r hr
    rw [uIcc_of_le hR.le] at hr
    exact gapPrimitive_hasDerivAt hε hr.1
  have he : EqOn (fun r ↦ r ^ 2 * f r) (fun r ↦ (1 / (4 * π)) * g r) (Ioo 0 R) := by
    intro r hr
    have := hr.1
    unfold f g
    field_simp
  calc
    _ = ∫ x in ball (0 : R3) R, f ‖x‖ := by
      apply integral_congr_ae
      filter_upwards [(volume.restrict (ball (0 : R3) R)).ae_ne (0 : R3)] with x hx
      rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (greenReg_le_green ε hx))]
      rfl
    _ = _ := by
      rw [integral_radial_ball R f, setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul,
        ← mul_assoc, mul_one_div_cancel (by positivity : 4 * π ≠ 0), one_mul,
        restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hR.le, hd]
      unfold gapPrimitive
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add, sqrt_sq hε.le, zero_mul]
      ring

theorem integral_gap_bound (hε : 0 < ε) (hR : 0 < R) :
    (∫ x in ball (0 : R3) R, ‖greenReg ε x - green x‖) ≤
      ε ^ 2 / 2 * (log (2 * R + ε) - log ε) := by
  have h₁ : R ≤ √(R ^ 2 + ε ^ 2) := le_sqrt_of_sq_le
    (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : R + √(R ^ 2 + ε ^ 2) ≤ 2 * R + ε := by
    have h : √(R ^ 2 + ε ^ 2) ≤ R + ε := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  rw [integral_gap_ball hε hR]
  linarith [mul_le_mul_of_nonneg_left h₁ hR.le,
    mul_le_mul_of_nonneg_left (log_le_log (by positivity) h₂) (sq_nonneg ε)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : R3 → F}

theorem greenReg_local_error (hε : 0 < ε) (hR : 0 < R)
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) :
    ‖(∫ x, greenReg ε x • φ x) - (∫ x, green x • φ x)‖ ≤
      ε ^ 2 / 2 * (log (2 * R + ε) - log ε) * B := by
  have hB := (norm_nonneg _).trans (hb 0)
  have hreg := (greenReg_contDiff hε).continuous.locallyIntegrable (μ := volume)
  have hi : Integrable (fun x ↦ greenReg ε x • φ x) volume :=
    hreg.integrable_smul_right_of_hasCompactSupport hφ hc
  rw [← integral_sub hi (integrable_green_smul hφ hc)]
  simp_rw [← sub_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : R3) R)
    (fun x hx ↦ by rw [hs x (not_lt.mp (mt mem_ball_zero_iff.mpr hx)), smul_zero])]
  refine (norm_integral_le_of_norm_le ((integrable_gap_ball hε R).mul_const B) ?_).trans ?_
  · filter_upwards with x
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (integral_gap_bound hε hR) hB

theorem greenReg_weak_sublinear [CompleteSpace F] (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ ↦ ‖(∫ x, greenReg ε x • (-(Δ φ x))) - φ 0‖ / ε)
      (𝓝[>] 0) (𝓝 0) := by
  have hd : Continuous (-(Δ φ)) := (laplacian_continuous hφ).neg
  have hk : HasCompactSupport (-(Δ φ)) := (laplacian_compact hc).neg
  obtain ⟨R, hr, hs⟩ := compact_test_bound hk
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuous hd
  have hp : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := ((hp.const_add (2 * R)).log (by positivity)).mul hp
  have h₂ := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  simp only [Real.rpow_one] at h₂
  have hu := ((h₁.sub h₂).div_const 2).mul_const B
  rw [mul_zero, sub_zero, zero_div, zero_mul] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_nonneg (norm_nonneg _) (le_of_lt hε)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have he := greenReg_local_error hε hr hd hk hs hb
    simp only [Pi.neg_apply] at he
    rw [integral_green_neg_laplacian hφ hc] at he
    exact (div_le_div_of_nonneg_right he hε.le).trans_eq (by field_simp)

end SeedCore.V5.B8Delta
