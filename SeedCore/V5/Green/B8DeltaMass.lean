import SeedCore.V5.Green.B8DeltaBase
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
Normalization of the regularized source. The Jacobian of polar coordinates
produces the factor r² and the area 4π, both for the Euclidean volume.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real Set Metric
open scoped Topology

namespace SeedCore.V5.B8Delta

/-- Polar integration in three dimensions, including the area constant. -/
theorem integral_radial (f : ℝ → ℝ) :
    (∫ x : R3, f ‖x‖) = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have hball : volume.real (ball (0 : R3) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  rw [integral_fun_norm_addHaar volume f, hball, nsmul_eq_mul, smul_eq_mul]
  have hd : Module.finrank ℝ R3 = 3 := by simp [R3]
  rw [hd]
  norm_num [smul_eq_mul]
  ring

/-- Radial primitive before multiplication by the surface area. -/
def radialPrimitive (ε r : ℝ) : ℝ :=
  (r / √(r ^ 2 + ε ^ 2)) ^ 3 / (4 * π)

theorem radialPrimitive_hasDerivAt {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (radialPrimitive ε) (r ^ 2 * sourceProfile ε r) r := by
  have hs : 0 < r ^ 2 + ε ^ 2 := by positivity
  have ht := ((hasDerivAt_id' r).fun_pow 2).add_const (ε ^ 2)
  have hu := (hasDerivAt_id' r).fun_div (ht.sqrt hs.ne') (sqrt_pos.2 hs).ne'
  unfold radialPrimitive sourceProfile
  convert ((hu.fun_pow 3).div_const (4 * π)) using 1
  norm_num
  have hs' := sq_sqrt hs.le
  field_simp
  ring_nf
  rw [hs']
  ring

theorem radialPrimitive_tendsto (ε : ℝ) :
    Tendsto (radialPrimitive ε) atTop (𝓝 (1 / (4 * π))) := by
  have ht : Tendsto (fun r : ℝ ↦ ε / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun r : ℝ ↦ √(1 + (ε / r) ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add (ht.pow 2)).sqrt
  have hv : Tendsto (fun r : ℝ ↦ r / √(r ^ 2 + ε ^ 2)) atTop (𝓝 1) := by
    refine (show Tendsto (fun r : ℝ ↦ (√(1 + (ε / r) ^ 2))⁻¹) atTop (𝓝 1) from
      by simpa using hu.inv₀ one_ne_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [show 1 + (ε / r) ^ 2 = (r ^ 2 + ε ^ 2) / r ^ 2 by field_simp]
    rw [sqrt_div (by positivity), sqrt_sq hr.le, inv_div]
  have hv' := (hv.pow 3).div_const (4 * π)
  rw [one_pow] at hv'
  unfold radialPrimitive
  exact hv'

theorem integral_source {ε : ℝ} (hε : 0 < ε) : (∫ x, source ε x) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (g := radialPrimitive ε) (g' := fun r ↦ r ^ 2 * sourceProfile ε r)
    (fun r _ ↦ radialPrimitive_hasDerivAt hε r)
    (fun r _ ↦ by unfold sourceProfile; positivity) (radialPrimitive_tendsto ε)
  unfold source
  rw [integral_radial (sourceProfile ε), h]
  simp [radialPrimitive]
  field_simp

theorem integrable_source {ε : ℝ} (hε : 0 < ε) : Integrable (source ε) volume :=
  integrable_of_integral_eq_one (integral_source hε)

theorem source_scaling {ε : ℝ} (hε : 0 < ε) (x : R3) :
    ε ^ 3 * source ε (ε • x) = source 1 x := by
  unfold source sourceProfile
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
    show (ε * ‖x‖) ^ 2 + ε ^ 2 = ε ^ 2 * (‖x‖ ^ 2 + 1 ^ 2) by ring,
    sqrt_mul (sq_nonneg ε), sqrt_sq hε.le]
  field_simp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_source_rescale {ε : ℝ} (hε : 0 < ε) (φ : R3 → F) :
    (∫ x, source ε x • φ x) = ∫ y, source 1 y • φ (ε • y) := by
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x ↦ source ε x • φ x) ε (hR := hε.le)
  rw [show Module.finrank ℝ R3 = 3 by simp [R3]] at he
  calc
    _ = ε ^ 3 • ∫ y, source ε (ε • y) • φ (ε • y) := by
      rw [he, smul_inv_smul₀ (by positivity)]
    _ = _ := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with y
      rw [smul_smul, source_scaling hε]

/-- Convergence to unit point mass on all bounded continuous Banach-valued
functions, not requiring a compact support condition. -/
theorem tendsto_integral_source_smul_of_bounded [CompleteSpace F] {φ : R3 → F}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    Tendsto (fun ε : ℝ ↦ ∫ x, source ε x • φ x) (𝓝[>] 0) (𝓝 (φ 0)) := by
  have h1 := integrable_source (ε := 1) one_pos
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ y, source 1 y • φ (ε • y))
      (𝓝[>] 0) (𝓝 (∫ y, source 1 y • φ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖source 1 y‖ * C)
      ?_ ?_ (h1.norm.mul_const C) ?_
    · filter_upwards with ε
      exact h1.aestronglyMeasurable.smul
        (show Continuous (fun y ↦ φ (ε • y)) by fun_prop).aestronglyMeasurable
    · filter_upwards with ε
      filter_upwards with y
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · filter_upwards with y
      have hy : ContinuousAt (fun ε : ℝ ↦ φ (ε • y)) 0 := by fun_prop
      have hy' : Tendsto (fun ε : ℝ ↦ φ (ε • y)) (𝓝[>] 0) (𝓝 (φ 0)) := by
        simpa using hy.continuousWithinAt (s := Ioi 0) |>.tendsto
      exact tendsto_const_nhds.smul hy'
  rw [integral_smul_const, integral_source one_pos, one_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_source_rescale hε φ).symm

theorem tendsto_integral_source_smul [CompleteSpace F] {φ : R3 → F}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, source ε x • φ x) (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨_, hC⟩ := hc.exists_bound_of_continuous hφ
  exact tendsto_integral_source_smul_of_bounded hφ hC

end SeedCore.V5.B8Delta
