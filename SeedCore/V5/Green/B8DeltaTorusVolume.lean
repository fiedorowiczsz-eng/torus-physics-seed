import SeedCore.V5.Green.B8DeltaTorusRegular

/-!
Dependence on the physical period. The regular part at unit period
determines the finite-volume correction at every other period.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter InnerProductSpace Laplacian Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R : ℝ} {x : R3}

theorem outerKernel_six (hR : 0 < R) : ContDiff ℝ 6 (outerKernel R) := by
  have hc : ContDiff ℝ 6 (cutoff R) :=
    unitCut.contDiff.comp (f := fun x : R3 ↦ R⁻¹ • x) (by fun_prop)
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (outerKernel_zero hR (by simpa using hR))
  · exact (contDiffAt_const.sub hc.contDiffAt).mul (green_smoothAt hx (n := 6))

theorem shellSource_four (hR : 0 < R) : ContDiff ℝ 4 (shellSource R) := by
  have hf := outerKernel_six hR
  have he : shellSource R = fun x ↦ ∑ i, along (axes i) (along (axes i) (outerKernel R)) x := by
    funext x
    exact laplacian_eq_sum_along axes (hf.of_le (by norm_num)).contDiffAt
  have hd (v : R3) : ContDiff ℝ 4 (along v (along v (outerKernel R))) := by
    have hu : ContDiff ℝ 5 (along v (outerKernel R)) :=
      (hf.fderiv_right (m := 5) (by norm_num)).clm_apply contDiff_const
    exact (hu.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const
  rw [he]
  simp only [Fin.sum_univ_three]
  exact ((hd _).add (hd _)).add (hd _)

theorem periodShell_four (hL : 0 < L) : ContDiff ℝ 4 (periodShell L) :=
  periodize_contDiff (n := 4) hL (by linarith : L / 4 < L / 2)
    (fun _ hx ↦ shellSource_support hL hx) (shellSource_four (by positivity))

theorem poleRemainder_four (hL : 0 < L) : ContDiff ℝ 4 (poleRemainder L) :=
  contDiff_const.sub (torusPotential_contDiff hL (n := 4) le_rfl (periodShell_four hL))

theorem poleRemainder_even (hL : 0 < L) (hx : ‖x‖ < L / 8) :
    poleRemainder L (-x) = poleRemainder L x := by
  by_cases hn : x = 0
  · simp [hn]
  have hi : x ∈ periodInterior L := mem_period_window (A := 2) le_rfl (by linarith)
  have he := torusGreen_even hL hi hn
  rw [torusGreen_near_pole hL (by rwa [norm_neg]) (neg_ne_zero.mpr hn),
    torusGreen_near_pole hL hx hn, green, green, norm_neg] at he
  exact add_left_cancel he

/-- Regular value of the normalized, unit-period Green function at its pole. -/
def robinConstant : ℝ := poleRemainder 1 0

theorem torusGreen_volume_formula (hL : 0 < L) (hx : ‖x‖ < L / 8) (hne : x ≠ 0) :
    torusGreen L x - green x = poleRemainder 1 (L⁻¹ • x) / L := by
  have hu : ‖L⁻¹ • x‖ < 1 / 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL]
    linarith
  have hi : L⁻¹ • x ∈ periodInterior 1 := mem_period_window (A := 2) le_rfl (by linarith)
  have hn := smul_ne_zero (inv_ne_zero hL.ne') hne
  have he := torusGreen_dilation one_pos hL hi hn
  rw [mul_one, smul_inv_smul₀ hL.ne', torusGreen_near_pole one_pos hu hn] at he
  have hg : green (L⁻¹ • x) = L * green x := by
    rw [green, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), green]
    simp only [one_div, mul_inv, inv_inv]
    ring
  rw [he, hg, add_div, mul_div_cancel_left₀ _ hL.ne']
  ring

theorem torusGreen_finite_part (hL : 0 < L) :
    Tendsto (fun x ↦ torusGreen L x - green x) (𝓝[≠] (0 : R3)) (𝓝 (robinConstant / L)) := by
  have ht : Tendsto (fun x : R3 ↦ L⁻¹ • x) (𝓝[≠] 0) (𝓝 0) := by
    have h := (tendsto_id (x := 𝓝 (0 : R3))).const_smul L⁻¹
    rw [smul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hd := ((poleRemainder_contDiff one_pos).continuous.tendsto 0).comp ht
  refine (hd.div_const L).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : R3) (by positivity : 0 < L / 8))] with x hn hx
  exact (torusGreen_volume_formula hL (mem_ball_zero_iff.mp hx) hn).symm

theorem torusGreen_expanding_correction {α : Type*} {l : Filter α} {d : α → ℝ} {y : α → R3}
    (hd : Tendsto d l atTop) (hy : Tendsto y l (𝓝 x)) (hn : ∀ᶠ j in l, y j ≠ 0) :
    Tendsto (fun j ↦ d j * (torusGreen (d j) (y j) - green (y j))) l (𝓝 robinConstant) := by
  have ht := hd.inv_tendsto_atTop.smul hy
  rw [zero_smul] at ht
  refine (((poleRemainder_contDiff one_pos).continuous.tendsto 0).comp ht).congr' ?_
  filter_upwards [hn, hd.eventually (eventually_gt_atTop (0 : ℝ)),
    (hy.norm.const_mul 8).eventually (gt_mem_nhds (show 8 * ‖x‖ < 8 * ‖x‖ + 1 by linarith)),
    hd.eventually (eventually_ge_atTop (8 * ‖x‖ + 1))] with j hj hpos hs ht'
  change 8 * ‖y j‖ < 8 * ‖x‖ + 1 at hs
  rw [Function.comp_apply, Pi.inv_apply, torusGreen_volume_formula hpos (by linarith) hj,
    mul_div_cancel₀ _ (ne_of_gt hpos)]

theorem poleRemainder_quadratic :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : R3, ‖x‖ < 1 / 8 →
      |poleRemainder 1 x - robinConstant| ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨B, hb, hd⟩ := (poleRemainder_periodic one_pos).derivative_bound one_pos
    (poleRemainder_four one_pos) (n := 2) (by decide)
  refine ⟨B / 2, by positivity, ?_⟩
  intro x hx
  have he := symmetric_second_spatial (poleRemainder_four one_pos) hd 0 x
  rw [zero_add, zero_sub, poleRemainder_even one_pos hx, abs_le] at he
  rw [robinConstant, abs_le]
  constructor <;> linarith

theorem torusGreen_volume_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 0 < L → ∀ x : R3, ‖x‖ < L / 8 → x ≠ 0 →
      |torusGreen L x - green x - robinConstant / L| ≤ B * ‖x‖ ^ 2 / L ^ 3 := by
  obtain ⟨B, hb, hu⟩ := poleRemainder_quadratic
  refine ⟨B, hb, ?_⟩
  intro L hL x hx hn
  have he : ‖L⁻¹ • x‖ = L⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  have hs : ‖L⁻¹ • x‖ < 1 / 8 := by rw [he, inv_mul_lt_iff₀ hL]; linarith
  rw [torusGreen_volume_formula hL hx hn, ← sub_div, abs_div, abs_of_pos hL]
  refine (div_le_div_of_nonneg_right (hu _ hs) hL.le).trans_eq ?_
  rw [he]
  ring

end SeedCore.V5.B8Delta
