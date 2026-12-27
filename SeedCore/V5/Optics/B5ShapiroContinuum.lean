import SeedCore.V5.Optics.B5ShapiroSmooth
import SeedCore.L5_OpticalStabilityAndRemainder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
Pochodna pełnej całki optycznej SEED względem siły pola. Różniczkowanie
pod znakiem całki uzasadniamy wspólnym ograniczeniem pochodnych w otoczeniu
próżni. Dopuszczone są obydwa znaki zaburzenia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Set MeasureTheory Filter Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder

/-- Jednolity argument dla ograniczonego ciągłego profilu potencjału. -/
theorem scaled_integral_variation {f P : ℝ → ℝ} {a b B : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hP : Continuous P) (hB : ∀ x, |P x| ≤ B) (hab : a ≤ b) :
    HasDerivAt (fun t => ∫ x in a..b, f (t * P x) - 1)
      (∫ x in a..b, deriv f 0 * P x) 0 := by
  let F := fun t x => f (t * P x) - 1
  let D := fun t x => deriv f (t * P x) * P x
  let M := |deriv f 0| + 1
  have hc : ContinuousAt (deriv f) 0 := (hf.derivWithin (m := 1) (by norm_num)).continuousAt
  have hu : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ f u ∧ |deriv f u| < M := by
    have hu' : |deriv f 0| < M := by unfold M; linarith
    filter_upwards [hf.eventually (by simp), hc.abs.eventually_lt continuousAt_const hu'] with u h₁ h₂
    exact ⟨h₁.differentiableAt two_ne_zero, h₂⟩
  obtain ⟨δ, hδ, hu'⟩ := Metric.mem_nhds_iff.mp hu
  let S := {t : ℝ | |t| * B < δ}
  have hs : S ∈ 𝓝 (0 : ℝ) :=
    (show ContinuousAt (fun t => |t| * B) (0 : ℝ) by fun_prop).eventually_lt
      continuousAt_const (by simpa using hδ)
  have he (t : ℝ) (ht : t ∈ S) (x : ℝ) :
      DifferentiableAt ℝ f (t * P x) ∧ |deriv f (t * P x)| < M := by
    apply hu'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)) ht
  have hF (t : ℝ) (ht : t ∈ S) : Continuous (F t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((he t ht x).1.continuousAt.comp (f := fun z => t * P z) (x := x)
      (hP.continuousAt.const_mul t)).sub continuousAt_const
  have hD : D 0 = fun x => deriv f 0 * P x := by funext x; simp [D]
  have hDc : Continuous (D 0) := by rw [hD]; exact continuous_const.mul hP
  let μ := volume.restrict (Ioc a b)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    filter_upwards [hs] with t ht
    exact (hF t ht).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ∀ t ∈ S, ‖D t x‖ ≤ M * B := by
    refine Eventually.of_forall fun x t ht => ?_
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (he t ht x).2.le (hB x) (abs_nonneg _) (by unfold M; positivity)
  have hd : ∀ᵐ x ∂μ, ∀ t ∈ S, HasDerivAt (F · x) (D t x) t := by
    refine Eventually.of_forall fun x t ht => ?_
    have hp : HasDerivAt (fun u => u * P x) (P x) t := by
      simpa using (hasDerivAt_id' t).mul_const (P x)
    exact ((he t ht x).1.hasDerivAt.comp t hp).sub_const 1
  have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => M * B) (μ := μ) hs hm
    (hF 0 (mem_of_mem_nhds hs)).integrableOn_Ioc hDc.aestronglyMeasurable
    hb continuous_const.integrableOn_Ioc hd).2
  rw [hD] at hi
  simp_rw [intervalIntegral.integral_of_le hab]
  exact hi

theorem full_shapiro_derivative (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L) :
    HasDerivAt (fun t => shapiroFullIntegral γ (t * GM) b L) (shapiroIntegral γ GM b L) 0 := by
  let P := fun x : ℝ => -GM / √(x ^ 2 + b ^ 2)
  have hP : Continuous P := by unfold P; fun_prop (disch := intros; positivity)
  have hB (x : ℝ) : |P x| ≤ |GM| / b := by
    have hr : b ≤ √(x ^ 2 + b ^ 2) := by
      simpa only [Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt
        (show b ^ 2 ≤ x ^ 2 + b ^ 2 by nlinarith)
    unfold P
    rw [abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le hb hr)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hb hr
  have hi := scaled_integral_variation (metricIndex_smooth γ 1) hP hB
    (show -L ≤ L by linarith)
  have he (t x : ℝ) : metricIndex γ 1 (t * P x) - 1 = shapiroFullIntegrand γ (t * GM) b x := by
    rw [metricIndex, mul_one, shapiroFullIntegrand]
    unfold P
    rw [show t * (-GM / √(x ^ 2 + b ^ 2)) = -(t * GM) / √(x ^ 2 + b ^ 2) by ring]
  have hd (x : ℝ) : deriv (metricIndex γ 1) 0 * P x = shapiroIntegrand γ GM b x := by
    rw [(metricIndex_derivative γ 1).deriv, shapiroIntegrand]
    unfold P
    ring
  simp_rw [he, hd] at hi
  exact hi

end SeedCore.V5.B5Shapiro
