import SeedCore.V5.Green.B8DeltaPlacedCell

/-!
Comparison with the limiting error on the unit lattice. The matched
finite-volume contribution is of order N⁻³ at nodes. Its variation
across a cell is of order N⁻². The same estimate with a radial weight
also controls the part outside the finite cube.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {d : Fin 2} {x : R3}

theorem infiniteError_radial_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : Fin 2, ∀ x : R3, |infiniteError d x| * ‖x‖ ^ 2 ≤ B := by
  obtain ⟨B, hb, hB⟩ := torusGridKernel_all_point_rate
  refine ⟨B, hb, ?_⟩
  intro d x
  by_cases hn : x = 0
  · rw [hn, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact hb
  refine le_of_tendsto ((unitError_tendsto d hn).abs.mul_const (‖x‖ ^ 2)) ?_
  have ht := width_tendsto.comp (parityIndex_tendsto d)
  filter_upwards [ht.eventually (eventually_gt_atTop (2 * ‖x‖))] with n he
  have hu := hB _ (width_pos (parityIndex d n)) (parityIndex d n) x
    (mem_period_window le_rfl he) hn
  rw [periodMesh_width_one, mul_one] at hu
  exact hu

theorem placedError_measurable (d : Fin 2) (hk : 8 ≤ width k) :
    Measurable (placedError d k 1) := by
  let f := fun y ↦ placedKernel d k 1 y - (green y + smoothVolume (width k) y)
  have he : placedError d k 1 = (placedDomain d k 1).indicator f := by
    funext y
    by_cases hy : y ∈ placedDomain d k 1
    · rw [placedError, Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.sub_apply,
        mul_one, placedDomain_model hk hy]
    · rw [placedError, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have hp : Measurable (placedKernel d k 1) :=
    (measurable_cellPotential k 1).comp (measurable_id.add_const _)
  have hg : Measurable green := by unfold green; fun_prop
  have hu : Continuous (smoothVolume (width k)) :=
    continuous_const.mul (unitRegular_contDiff.continuous.comp (by fun_prop))
  rw [he]
  exact (hp.sub (hg.add hu.measurable)).indicator (measurableSet_placedDomain d k 1)

theorem smoothVolume_lipschitz :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℝ, 0 < N → ∀ u v : R3,
      |smoothVolume N u - smoothVolume N v| ≤ B * ‖u - v‖ / N ^ 2 := by
  obtain ⟨B, hb, hB⟩ := unitRegular_lipschitz
  refine ⟨B, hb, ?_⟩
  intro N hN u v
  rw [smoothVolume, smoothVolume, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  refine (mul_le_mul_of_nonneg_left (hB _ _) (inv_pos.mpr hN).le).trans_eq ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN)]
  ring

theorem placedError_interior_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ d : Fin 2, ∀ k : ℕ, 8 ≤ width k →
      ∀ x ∈ placedDomain d k 1, |placedError d k 1 x - infiniteError d x| ≤ D / width k ^ 2 := by
  obtain ⟨C, hc, hC⟩ := pointGreen_infinite_volume
  obtain ⟨B, hb, hB⟩ := smoothVolume_lipschitz
  refine ⟨C + 2 * B, by positivity, ?_⟩
  intro d k hk x hx
  obtain ⟨i, hi, he, hu⟩ := placedDomain_node hx
  have hp := width_pos k
  have h₁ := hC k i
  have h₂ := hB _ hp (grid 1 i) x
  rw [placedError, Set.indicator_of_mem hx, Pi.sub_apply, mul_one, placedDomain_model hk hx,
    hi, infiniteError, he, add_div]
  refine le_trans (le_of_eq ?_) (((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans ?_)
  · congr 1
    ring
  · refine add_le_add (div_le_div_of_nonneg_left hc.le (by positivity) ?_)
      (div_le_div_of_nonneg_right ?_ (by positivity))
    · exact pow_le_pow_right₀ (by linarith : 1 ≤ width k) (by decide : 2 ≤ 3)
    · rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hu hb

theorem placedError_profile_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ d : Fin 2, ∀ k : ℕ, 8 ≤ width k → ∀ x : R3,
      |placedError d k 1 x - infiniteError d x| * (‖x‖ + width k) ^ 2 ≤ D := by
  obtain ⟨A, ha, hA⟩ := placedError_interior_bound
  obtain ⟨B, hb, hB⟩ := infiniteError_radial_bound
  refine ⟨max (9 * A) (25 * B), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro d k hk x
  have hp := width_pos k
  by_cases hx : x ∈ placedDomain d k 1
  · refine le_trans ?_ (le_max_left _ _)
    have hu : ‖x‖ + width k ≤ 3 * width k := by linarith [placedDomain_outer hk hx]
    exact (mul_le_mul (hA d k hk x hx) (pow_le_pow_left₀ (by positivity) hu 2)
      (sq_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  · refine le_trans ?_ (le_max_right _ _)
    rw [placedError, Set.indicator_of_notMem hx, zero_sub, abs_neg]
    have hn : width k / 4 ≤ ‖x‖ := le_of_not_gt fun h ↦ hx (placedDomain_inner d hk h)
    calc
      _ ≤ |infiniteError d x| * (5 * ‖x‖) ^ 2 := by gcongr; linarith
      _ = 25 * (|infiniteError d x| * ‖x‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB d x) (by norm_num)

end SeedCore.V5.B8Delta
