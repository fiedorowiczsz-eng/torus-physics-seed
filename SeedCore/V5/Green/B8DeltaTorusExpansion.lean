import SeedCore.V5.Green.B8DeltaTorusHessian

/-!
The constant term is the regular value at the pole. The next term is
explicit and isotropic. The remainder is uniform in the period and in
the direction of approach to the pole.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem poleRemainder_expansion :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : R3, ‖x‖ < 1 / 8 →
      |poleRemainder 1 x - robinConstant - ‖x‖ ^ 2 / 6| ≤ B * ‖x‖ ^ 4 := by
  obtain ⟨M, hm, hd⟩ := (poleRemainder_periodic one_pos).derivative_bound one_pos
    (poleRemainder_four one_pos) (n := 4) le_rfl
  refine ⟨M / 24, by positivity, ?_⟩
  intro x hx
  let f := fun t : ℝ ↦ poleRemainder 1 (t • x)
  have hc : ContDiff ℝ 4 f := (poleRemainder_four one_pos).comp (by fun_prop)
  have hb (t : ℝ) : ‖iteratedDeriv 4 f t‖ ≤ M * ‖x‖ ^ 4 := by
    have hu := derivative_along_line (poleRemainder_four one_pos) 0 x t (by decide : 4 ≤ 4)
    simp only [zero_add] at hu
    rw [show iteratedDeriv 4 f t = _ from hu]
    refine ((iteratedFDeriv ℝ 4 (poleRemainder 1) (t • x)).le_opNorm _).trans ?_
    simpa using mul_le_mul_of_nonneg_right (hd (t • x)) (by positivity : 0 ≤ ‖x‖ ^ 4)
  have he := centered_taylor_bound hc hb one_pos
  unfold f at he
  rw [robinHessian_line, robinHessian_value, zero_smul, one_smul, neg_smul, one_smul,
    poleRemainder_even one_pos hx, one_pow, one_pow, mul_one, one_mul, abs_le] at he
  rw [robinConstant, abs_le]
  constructor <;> linarith

theorem torusGreen_volume_expansion :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 0 < L → ∀ x : R3, ‖x‖ < L / 8 → x ≠ 0 →
      |torusGreen L x - green x - robinConstant / L - ‖x‖ ^ 2 / (6 * L ^ 3)| ≤
        B * ‖x‖ ^ 4 / L ^ 5 := by
  obtain ⟨B, hb, hu⟩ := poleRemainder_expansion
  refine ⟨B, hb, ?_⟩
  intro L hL x hx hn
  have he : ‖L⁻¹ • x‖ = L⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  have hs : ‖L⁻¹ • x‖ < 1 / 8 := by rw [he, inv_mul_lt_iff₀ hL]; linarith
  have hq : ‖x‖ ^ 2 / (6 * L ^ 3) = ‖L⁻¹ • x‖ ^ 2 / 6 / L := by
    rw [he]
    ring
  rw [torusGreen_volume_formula hL hx hn, hq, ← sub_div, ← sub_div, abs_div, abs_of_pos hL]
  refine (div_le_div_of_nonneg_right (hu _ hs) hL.le).trans_eq ?_
  rw [he]
  ring

theorem torusGreen_expanding_second {x : R3} (hx : x ≠ 0) :
    Tendsto (fun L : ℝ ↦ L ^ 3 * (torusGreen L x - green x - robinConstant / L))
      atTop (𝓝 (‖x‖ ^ 2 / 6)) := by
  obtain ⟨B, _, hu⟩ := torusGreen_volume_expansion
  have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2 |>.const_mul (B * ‖x‖ ^ 4)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop (8 * ‖x‖),
    ht.eventually (gt_mem_nhds hε)] with L hL hs
  have hp : 0 < L := lt_of_le_of_lt (by positivity) hL
  rw [Real.dist_eq]
  have he := mul_le_mul_of_nonneg_left (hu L hp x (by linarith) hx) (by positivity : 0 ≤ L ^ 3)
  rw [← abs_of_pos (by positivity : 0 < L ^ 3), ← abs_mul] at he
  rw [abs_of_pos (by positivity : 0 < L ^ 3)] at he
  have he' : L ^ 3 * (torusGreen L x - green x - robinConstant / L - ‖x‖ ^ 2 / (6 * L ^ 3)) =
      L ^ 3 * (torusGreen L x - green x - robinConstant / L) - ‖x‖ ^ 2 / 6 := by
    field_simp
  rw [he', show L ^ 3 * (B * ‖x‖ ^ 4 / L ^ 5) = B * ‖x‖ ^ 4 * (L⁻¹) ^ 2 by
    field_simp] at he
  exact he.trans_lt hs

end SeedCore.V5.B8Delta
