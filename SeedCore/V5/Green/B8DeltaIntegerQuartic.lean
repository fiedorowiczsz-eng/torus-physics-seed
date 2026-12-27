import SeedCore.V5.Green.B8DeltaIntegerEven
import SeedCore.V5.Green.B8DeltaIntegerHarmonic

/-!
Sharp finite-volume comparison of potential differences in lattice
units. A discrete harmonic estimate of fourth order and the three
coordinate reflections leave a quartic remainder, uniformly from a
single edge up to a fixed fraction of the period.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem harmonicImage_quartic :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ m : Z3, ‖integerPoint m‖ < width k / 8 →
      |harmonicImage k m - harmonicImage k 0| ≤ B * ‖integerPoint m‖ ^ 4 / width k ^ 5 := by
  obtain ⟨A, ha, hA⟩ := harmonicImage_bound
  obtain ⟨D, hd, hD⟩ := integerHarmonicBound_curvature
  let B := D ^ 2 * A / 4
  let C := 2 * A * 4096 ^ 4
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < C := by unfold C; positivity
  refine ⟨max B C, hb.trans_le (le_max_left _ _), ?_⟩
  intro k m hm
  have hp := width_pos k
  rcases le_or_gt 4096 (width k) with hk | hk
  · have he (a b : Fin 3) (n : Z3) (hn : ‖integerPoint n‖ ≤ ‖integerPoint m‖) :
        |integerCurvature b (integerCurvature a (harmonicImage k)) n| ≤ D ^ 2 * A / width k ^ 5 := by
      have h₁ := hD k hk _ _ (by positivity) _ (hA k) a
      have h₂ := hD k hk _ _ (by positivity) _ h₁ b
      exact (h₂ n (by linarith)).1.trans_eq (by ring)
    have hu := (harmonicImage_even k).quartic (harmonicImage_curvature_zero k)
      (by positivity) he
    calc
      _ ≤ B * ‖integerPoint m‖ ^ 4 / width k ^ 5 := hu.trans_eq (by unfold B; ring)
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · by_cases hz : m = 0
    · rw [hz, sub_self, abs_zero]
      positivity
    have hu := integerPoint_one_le hz
    have ht := (abs_sub _ _).trans (add_le_add (hA k m (by linarith)).1
      (hA k 0 (by rw [integerPoint_zero, norm_zero]; positivity)).1)
    calc
      _ ≤ 2 * A * width k ^ 4 / width k ^ 5 := ht.trans_eq (by field_simp; ring)
      _ ≤ C / width k ^ 5 := by unfold C; gcongr
      _ ≤ max B C * ‖integerPoint m‖ ^ 4 / width k ^ 5 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (le_max_right B C).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))

theorem finiteKernel_drop_expansion :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ m : Z3,
      let r := ‖integerPoint m‖
      r < width k / 8 →
      |finiteKernel k 0 - finiteKernel k m - (infiniteGreen 0 - infiniteGreen m) +
        r ^ 2 / (6 * width k ^ 3)| ≤ B * r ^ 4 / width k ^ 5 := by
  obtain ⟨B, hb, hB⟩ := harmonicImage_quartic
  refine ⟨B, hb, ?_⟩
  intro k m r hr
  have he := hB k m hr
  rw [abs_sub_comm, harmonicImage, harmonicImage, integerPoint_zero, norm_zero] at he
  refine le_trans (le_of_eq ?_) he
  congr 1
  unfold r
  ring

theorem finiteKernel_drop_correction (m : Z3) :
    Tendsto (fun k ↦ width k ^ 3 *
      (finiteKernel k 0 - finiteKernel k m - (infiniteGreen 0 - infiniteGreen m)))
      atTop (𝓝 (-(‖integerPoint m‖ ^ 2) / 6)) := by
  obtain ⟨B, _, hB⟩ := finiteKernel_drop_expansion
  have hu := ((tendsto_pow_atTop (n := 2) (by decide)).comp width_tendsto).const_div_atTop
    (B * ‖integerPoint m‖ ^ 4)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [width_tendsto.eventually (eventually_gt_atTop (8 * ‖integerPoint m‖)),
    hu.eventually (gt_mem_nhds hε)] with k h₁ h₂
  have hp := width_pos k
  have he := mul_le_mul_of_nonneg_left (hB k m (by linarith)) (by positivity : 0 ≤ width k ^ 3)
  rw [← abs_of_nonneg (by positivity : 0 ≤ width k ^ 3), ← abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ width k ^ 3)] at he
  rw [Real.dist_eq]
  refine (le_trans (le_of_eq ?_) he).trans_lt ?_
  · congr 1
    field_simp
    ring
  · rw [show width k ^ 3 * (B * ‖integerPoint m‖ ^ 4 / width k ^ 5) =
      B * ‖integerPoint m‖ ^ 4 / width k ^ 2 by field_simp]
    exact h₂

end SeedCore.V5.B8Delta
