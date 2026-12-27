import SeedCore.V5.Green.B8DeltaTestLimit
import SeedCore.V5.Green.B8DeltaAverages
import SeedCore.V5.Green.B8DeltaOscillation
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
Pointwise free-space limit off the pole. Compare a node to a nearby
nonnegative average of total mass one. The local error is controlled by
the uniform field estimate, and the averages by the two integral limits.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {x : R3} {δ h ε : ℝ} {k : ℕ} {f : R3 → ℝ}

theorem green_continuousAt (hx : x ≠ 0) : ContinuousAt green x :=
  (green_harmonicAt hx).1.continuousAt

theorem exists_test_average (hx : x ≠ 0) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ f : R3 → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y, f y ≠ 0 → ‖y - x‖ < δ) ∧ (∫ y, f y) = 1 ∧
      |(∫ y, green y * f y) - green x| ≤ ε := by
  obtain ⟨η, hη, hu⟩ := Metric.continuousAt_iff.mp (green_continuousAt hx) ε hε
  let d := min δ η
  have hd : 0 < d := lt_min hδ hη
  let b : ContDiffBump x := ⟨d / 2, d, half_pos hd, half_lt_self hd⟩
  let g := b.normed volume
  have hg (y : R3) (hy : g y ≠ 0) : ‖y - x‖ < d := by
    have hm : y ∈ Function.support g := hy
    rw [show Function.support g = Metric.ball x d from b.support_normed_eq,
      Metric.mem_ball, dist_eq_norm] at hm
    exact hm
  have hi : Integrable g volume := b.integrable_normed
  have h₁ : (∫ y, g y) = 1 := b.integral_normed
  have h₂ : Integrable (fun y ↦ green y * g y) volume :=
    integrable_green_smul b.continuous_normed b.hasCompactSupport_normed
  refine ⟨g, b.continuous_normed, b.hasCompactSupport_normed, b.nonneg_normed,
    fun y hy ↦ (hg y hy).trans_le (min_le_left _ _), h₁, ?_⟩
  have he : (∫ y, green x * g y) = green x := by rw [integral_const_mul, h₁, mul_one]
  rw [← Real.norm_eq_abs, ← he, ← integral_sub h₂ (hi.const_mul _)]
  refine (norm_integral_le_of_norm_le (hi.const_mul ε) ?_).trans_eq ?_
  · filter_upwards with y
    by_cases hy : g y = 0
    · simp [hy]
    have hm := hu (x := y) (by rw [dist_eq_norm]; exact (hg y hy).trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hm
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ g y from b.nonneg_normed y)]
    exact mul_le_mul_of_nonneg_right hm.le (b.nonneg_normed y)
  · rw [integral_const_mul, h₁, mul_one]

theorem scaledGreen_average (hh : 0 < h) (hf : ∀ y, 0 ≤ f y)
    (hpos : 0 < cellSum k h f) (i : Cube k)
    (he : ∀ j : Cube k, f (grid h j) ≠ 0 → |scaledGreen h i - scaledGreen h j| ≤ ε) :
    |scaledGreen h i - sampledPotential k h f / cellSum k h f| ≤ ε := by
  rw [show scaledGreen h i - sampledPotential k h f / cellSum k h f =
    (scaledGreen h i * cellSum k h f - sampledPotential k h f) / cellSum k h f by field_simp,
    abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  rw [sampledPotential, cellSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : f (grid h j) = 0
  · simp [hj]
  have hn : 0 ≤ h ^ 3 * f (grid h j) := mul_nonneg (by positivity) (hf _)
  rw [show scaledGreen h i * (h ^ 3 * f (grid h j)) -
    h ^ 3 * (pointGreen k j / h) * f (grid h j) =
    (scaledGreen h i - scaledGreen h j) * (h ^ 3 * f (grid h j)) by unfold scaledGreen; ring,
    abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right (he j hj) hn

variable {α : Type*} {l : Filter α} {K : α → ℕ} {d : α → ℝ}

/-- Uniform estimate on all nodes near a given nonzero point. -/
theorem scaledGreen_near (hd : Tendsto d l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (K j : ℝ) * d j) l atTop)
    (hx : x ≠ 0) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in l, ∀ i : Cube (K j), ‖grid (d j) i - x‖ < δ →
      |scaledGreen (d j) i - green x| < ε := by
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra! h
    exact hx (by ext a; exact h a)
  let ρ := |x b| / 3
  have hr : 0 < ρ := div_pos (abs_pos.mpr hb) (by norm_num)
  let L := 6 * (fieldConstant / ρ ^ 2)
  have hL' : 0 < L := mul_pos (by norm_num) (div_pos fieldConstant_pos (by positivity))
  let δ := min ρ ((ε / 3) / L)
  have hδ : 0 < δ := lt_min hr (by positivity)
  have hsmall : L * δ ≤ ε / 3 := (le_div_iff₀' hL').mp (min_le_right _ _)
  obtain ⟨g, hg, hc, hnn, hs, h₁, h₂⟩ := exists_test_average hx
    (by positivity : 0 < ε / 3) hδ
  have ht := cellSum_limit hd hL hg hc
  rw [h₁] at ht
  have hu := (sampledPotential_limit hd hL hg hc).div ht one_ne_zero
  rw [div_one] at hu
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hd.eventually self_mem_nhdsWithin,
    (hd.mono_right nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (by positivity : 0 < ρ / 32)),
    (half_width_tendsto hd hL).eventually (eventually_ge_atTop ρ), ht.eventually (lt_mem_nhds one_pos),
    Metric.tendsto_nhds.mp hu (ε / 3) (by positivity)] with j hj hj' hkj hp hu'
  change 0 < d j at hj
  change d j ≤ ρ / 32 at hj'
  change ρ ≤ (↑(K j / 2) : ℝ) * d j at hkj
  change 0 < cellSum (K j) (d j) g at hp
  intro i hi
  have he : |scaledGreen (d j) i - sampledPotential (K j) (d j) g / cellSum (K j) (d j) g| ≤
      ε / 3 := by
    apply scaledGreen_average hj hnn hp i
    intro w hw
    exact (scaledGreen_oscillation hj (by linarith : 32 * d j ≤ ρ) hkj
      (show 3 * ρ ≤ |x b| by unfold ρ; linarith) (min_le_left _ _) hi.le
      (hs _ hw).le).trans hsmall
  simp only [Pi.div_apply] at hu'
  rw [Real.dist_eq, abs_lt] at hu'
  rw [abs_le] at he h₂
  rw [abs_lt]
  constructor <;> linarith

/-- All convergent sequences of grid nodes away from the pole, including
axial and planar directions. Refinement and volume expansion are independent. -/
theorem scaledGreen_tendsto (hd : Tendsto d l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (K j : ℝ) * d j) l atTop)
    (i : ∀ j, Cube (K j)) (hx : x ≠ 0)
    (hi : Tendsto (fun j ↦ grid (d j) (i j)) l (𝓝 x)) :
    Tendsto (fun j ↦ scaledGreen (d j) (i j)) l (𝓝 (1 / (4 * π * ‖x‖))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hu⟩ := scaledGreen_near hd hL hx hε
  filter_upwards [hu, Metric.tendsto_nhds.mp hi δ hδ] with j hj hj'
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hj'
  exact hj (i j) hj'

end SeedCore.V5.B8Delta
