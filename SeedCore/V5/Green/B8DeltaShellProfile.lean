import SeedCore.V5.Green.B8DeltaCompactQuadrature
import SeedCore.V5.Green.B8DeltaPointScale

/-!
For bounded observation points far from the origin, the product of the
shell and the translated kernel is a smooth family in the reciprocal
period. At reciprocal period zero the same formula remains smooth.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

abbrev ProfileArgs := (ℝ × R3) × R3

def shellProfile (z : ProfileArgs) :=
  (outerKernel 1 (z.2 - z.1.2) + z.1.1 * unitRegular (z.1.1 • (z.2 - z.1.2))) *
    shellSource 1 z.2

def shellSection (t : ℝ) (x y : R3) := shellProfile ((t, x), y)

theorem shellProfile_contDiff : ContDiff ℝ 4 shellProfile := by
  have hc : ContDiff ℝ 4 (fun z : ProfileArgs ↦ z.2 - z.1.2) := by fun_prop
  exact ((outerKernel_contDiff one_pos |>.comp hc).add
    ((contDiff_fst.comp contDiff_fst).mul
      (unitRegular_contDiff.comp ((contDiff_fst.comp contDiff_fst).smul hc)))).mul
    ((shellSource_four one_pos).comp contDiff_snd)

theorem shellSection_contDiff (t : ℝ) (x : R3) : ContDiff ℝ 4 (shellSection t x) :=
  shellProfile_contDiff.comp (f := fun y : R3 ↦ ((t, x), y)) (by fun_prop)

theorem shellSection_zero (t : ℝ) (x y : R3) (hy : 3 ≤ ‖y‖) : shellSection t x y = 0 := by
  unfold shellSection shellProfile
  simp only [shellSource_outer one_pos (by linarith : 2 * 1 < ‖y‖), mul_zero]

theorem shellSection_compact (t : ℝ) (x : R3) : HasCompactSupport (shellSection t x) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 3)
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h ↦ hy (shellSection_zero t x y h.le)

theorem section_derivative_bound (f : ProfileArgs → ℝ) (hf : ContDiff ℝ 4 f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ x : R3, ‖x‖ ≤ 256 →
      ∀ y : R3, ‖y‖ ≤ 3 →
        ‖iteratedFDeriv ℝ 2 (fun z : R3 ↦ f ((t, x), z)) y‖ ≤ B := by
  let J := ContinuousLinearMap.inr ℝ (ℝ × R3) R3
  have hd := hf.continuous_iteratedFDeriv (m := 2) (by norm_num)
  obtain ⟨B, hb⟩ := (isCompact_closedBall (0 : ProfileArgs) 256).exists_bound_of_continuousOn
    hd.continuousOn
  have hB := (norm_nonneg _).trans (hb 0 (mem_closedBall_self (by norm_num)))
  refine ⟨B * ∏ _i : Fin 2, ‖J‖, by positivity, ?_⟩
  intro t ht x hx y hy
  let p : ProfileArgs := ((t, x), 0)
  have he : (fun z : R3 ↦ f ((t, x), z)) = (fun q ↦ f (p + q)) ∘ J := by
    funext z
    simp [J, p]
  have hc : ContDiff ℝ 4 (fun q ↦ f (p + q)) := hf.comp (by fun_prop)
  have hm : p + J y ∈ closedBall (0 : ProfileArgs) 256 := by
    have hu : p + J y = ((t, x), y) := by simp [J, p]
    rw [hu, mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (max_le (by linarith) hx) (by linarith)
  rw [he, J.iteratedFDeriv_comp_right hc y (by norm_num), iteratedFDeriv_comp_add_left]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right (hb _ hm) (by positivity))

theorem shellSection_derivative_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ x : R3, ‖x‖ ≤ 256 →
      ∀ y : R3, ‖iteratedFDeriv ℝ 2 (shellSection t x) y‖ ≤ B := by
  obtain ⟨B, hb, hB⟩ := section_derivative_bound shellProfile shellProfile_contDiff
  refine ⟨B, hb, ?_⟩
  intro t ht x hx y
  by_cases hy : ‖y‖ ≤ 3
  · exact hB t ht x hx y hy
  have he : shellSection t x =ᶠ[𝓝 y] (0 : R3 → ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp hy))] with z hz
    exact shellSection_zero t x z (le_of_lt hz)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  exact hb

end SeedCore.V5.B8Delta
