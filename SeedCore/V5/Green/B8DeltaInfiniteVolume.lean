import SeedCore.V5.Green.B8DeltaInfiniteGreen

/-!
Matched finite-volume correction, uniform over the entire centered
cube. This also covers its singular site, because the order N⁻³ estimate
for the difference of the regularized kernels holds at the origin.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {m : Z3} {x : R3}

theorem pointGreen_smooth_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ i : Cube k,
      |pointGreen k i - smoothVolume (width k) (grid 1 i) - green (grid 1 i)| ≤
        B / (‖grid 1 i‖ + 1) ^ 3 := by
  obtain ⟨B, hb, hB⟩ := scaledGreen_node_rate
  refine ⟨B, hb, ?_⟩
  intro k i
  have hp := width_pos k
  have hi : ∀ a, |grid 1 i a| < 3 * width k / 4 := by
    intro a
    have hu : |grid 1 i a| ≤ width k / 2 := grid_in_closed_period one_pos (mul_one _) i a
    linarith
  have he := hB k 1 one_pos i
  rw [scaledGreen, div_one, mul_one, ← show width k = (k : ℝ) + 1 from rfl,
    physicalKernel_formula hp hi, one_pow, mul_one, siteRadius] at he
  rw [sub_sub, add_comm (smoothVolume _ _)]
  exact he

theorem pointGreen_infinite_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ i : Cube k,
      |pointGreen k i - infiniteGreen (integerOffset i) - smoothVolume (width k) (grid 1 i)| ≤
        C / width k ^ 3 := by
  obtain ⟨D, hd, hD⟩ := finiteRemainder_rate
  obtain ⟨A, ha, hA⟩ := pointGreen_smooth_bound
  obtain ⟨B, hb, hB⟩ := infiniteGreen_coulomb_bound
  refine ⟨max D ((A + B) * 8 ^ 3), hd.trans_le (le_max_left _ _), ?_⟩
  intro k i
  have hp := width_pos k
  rw [sub_right_comm]
  by_cases hi : width k / 8 ≤ ‖grid 1 i‖ + 1
  · have he := hB (integerOffset i)
    rw [integerPoint_offset, abs_sub_comm] at he
    refine (abs_sub_le _ (green (grid 1 i)) _).trans ((add_le_add (hA k i) he).trans ?_)
    rw [← add_div]
    calc
      _ ≤ (A + B) / (width k / 8) ^ 3 := by gcongr
      _ = (A + B) * 8 ^ 3 / width k ^ 3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hk : 8 ≤ width k := by linarith [norm_nonneg (grid 1 i)]
    have he := hD k hk (integerOffset i) (by rw [integerPoint_offset]; linarith)
    simp only [finiteRemainder, Pi.sub_apply, Function.comp_apply, integerPoint_offset,
      finiteKernel, integerNode_offset] at he
    exact he.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

theorem smoothVolume_near {N : ℝ} (hN : 0 < N) (hx : ‖x‖ < N / 8) :
    smoothVolume N x = poleRemainder 1 (N⁻¹ • x) / N := by
  have he : ‖N⁻¹ • x‖ < 1 / 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), inv_mul_lt_iff₀ hN]
    linarith
  rw [smoothVolume, (unitRegular_eq (by linarith : ‖N⁻¹ • x‖ < 3)).eq_of_nhds, Pi.sub_apply,
    (outerKernel_zero (by norm_num : (0 : ℝ) < 1 / 8) he).eq_of_nhds, sub_zero, inv_mul_eq_div]

theorem smoothVolume_zero (k : ℕ) : smoothVolume (width k) 0 = robinConstant / width k := by
  have hp := width_pos k
  rw [smoothVolume_near hp (by rw [norm_zero]; positivity), smul_zero, robinConstant]

theorem pointGreen_diagonal_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      |pointGreen k (center k) - infiniteGreen 0 - robinConstant / width k| ≤ C / width k ^ 3 := by
  obtain ⟨C, hc, hC⟩ := pointGreen_infinite_volume
  refine ⟨C, hc, ?_⟩
  intro k
  simpa only [integerOffset_center, grid_center, smoothVolume_zero] using hC k (center k)

theorem infiniteGreen_diagonal_pos : 1 / 144 ≤ infiniteGreen 0 := by
  refine ge_of_tendsto (finiteKernel_tendsto 0) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [finiteKernel, integerNode_zero]
  exact chargeGreen_diagonal_lower (m := k) hk (center k)

theorem finiteKernel_diagonal_correction :
    Tendsto (fun k ↦ width k * (finiteKernel k 0 - infiniteGreen 0)) atTop (𝓝 robinConstant) := by
  obtain ⟨C, _, hC⟩ := pointGreen_diagonal_expansion
  have hu := ((tendsto_pow_atTop (n := 2) (by decide)).comp width_tendsto).const_div_atTop C
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with k hk
  have hp := width_pos k
  rw [Real.dist_eq, finiteKernel, integerNode_zero,
    show width k * (pointGreen k (center k) - infiniteGreen 0) - robinConstant =
      width k * (pointGreen k (center k) - infiniteGreen 0 - robinConstant / width k) by field_simp,
    abs_mul, abs_of_pos hp]
  exact ((mul_le_mul_of_nonneg_left (hC k) hp.le).trans_eq
    (by field_simp : width k * (C / width k ^ 3) = C / width k ^ 2)).trans_lt hk

end SeedCore.V5.B8Delta
