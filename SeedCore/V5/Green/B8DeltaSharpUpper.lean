import SeedCore.V5.Green.B8DeltaPointScale
import SeedCore.V5.Green.B8DeltaResolution

/-!
The maximum pole size controls a ball of radius h. The inverse-square
error controls the complement. One integrable radial function gives the
two estimates at once and works for any physical period.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Real Filter
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {L h : ℝ} {y : R3}

theorem torusGreen_point_bound (hL : 0 < L) (hy : y ∈ periodInterior L) (hn : y ≠ 0) :
    |torusGreen L y| ≤ greenConstant / ‖y‖ :=
  le_of_tendsto' (torusGridKernel_tendsto hL hy hn).abs
    (fun k ↦ torusGridKernel_bound hL k (mem_periodCell_of_abs_lt hy) hn)

theorem torusGridKernel_error_bound (hL : 0 < L) (k : ℕ) (hy : y ∈ periodInterior L)
    (hn : y ≠ 0) :
    |torusGridKernel L k y - torusGreen L y| * ‖y‖ ≤ 2 * greenConstant := by
  rw [← le_div_iff₀ (norm_pos_iff.mpr hn), two_mul, add_div]
  exact (abs_sub _ _).trans (add_le_add
    (torusGridKernel_bound hL k (mem_periodCell_of_abs_lt hy) hn)
    (torusGreen_point_bound hL hy hn))

theorem torusGridKernel_all_point_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, ∀ y : R3,
      y ∈ periodInterior L → y ≠ 0 →
        |torusGridKernel L k y - torusGreen L y| * ‖y‖ ^ 2 ≤ C * periodMesh L k := by
  obtain ⟨C, hc, hC⟩ := torusGridKernel_point_rate
  have hg := greenConstant_pos
  refine ⟨C + 16 * greenConstant, by positivity, ?_⟩
  intro L hL k y hy hn
  have hh := periodMesh_pos hL k
  by_cases hk : 8 ≤ k + 1
  · exact (hC L hL k hk y hy hn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hh.le)
  have hk' : (k : ℝ) + 1 ≤ 8 := by exact_mod_cast le_of_not_ge hk
  have hu : ‖y‖ ≤ L := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      periodCell_subset_closedBall L (mem_periodCell_of_abs_lt hy)
  have ht : ‖y‖ ≤ 8 * periodMesh L k :=
    hu.trans ((periodMesh_width L k).symm.le.trans (mul_le_mul_of_nonneg_right hk' hh.le))
  rw [sq, ← mul_assoc]
  refine (mul_le_mul (torusGridKernel_error_bound hL k hy hn) ht (norm_nonneg _)
    (by positivity)).trans ?_
  linarith [mul_nonneg hc hh.le]

theorem square_meshWeight_bound {e C D : ℝ} (hh : 0 < h) (hn : y ≠ 0)
    (h₁ : |e| * ‖y‖ ≤ D) (h₂ : |e| * ‖y‖ ^ 2 ≤ C * h) :
    ‖e‖ ^ 2 ≤ (C + D) ^ 2 * meshWeight h y := by
  have hp := norm_pos_iff.mpr hn
  have ht : |e| * (‖y‖ * (‖y‖ + h)) ≤ (C + D) * h := by
    linarith [mul_le_mul_of_nonneg_right h₁ hh.le]
  have he := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, mul_pow, mul_pow] at he
  rw [Real.norm_eq_abs, meshWeight, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact he

theorem torusGridKernel_squared_majorant :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, ∀ y : R3,
      y ∈ periodInterior L → y ≠ 0 →
        ‖torusGridKernel L k y - torusGreen L y‖ ^ 2 ≤ B * meshWeight (periodMesh L k) y := by
  obtain ⟨C, hc, hC⟩ := torusGridKernel_all_point_rate
  have hg := greenConstant_pos
  refine ⟨(C + 2 * greenConstant) ^ 2, by positivity, ?_⟩
  intro L hL k y hy hn
  exact square_meshWeight_bound (periodMesh_pos hL k) hn (torusGridKernel_error_bound hL k hy hn)
    (hC L hL k y hy hn)

theorem torusGridKernel_L2_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ,
      (∫ y in periodCell L, ‖torusGridKernel L k y - torusGreen L y‖ ^ 2) ≤ C * periodMesh L k := by
  obtain ⟨B, hb, hB⟩ := torusGridKernel_squared_majorant
  refine ⟨B * (4 * π), by positivity, ?_⟩
  intro L hL k
  have hh := periodMesh_pos hL k
  have hi : IntegrableOn (fun y ↦ ‖torusGridKernel L k y - torusGreen L y‖ ^ 2)
      (periodCell L) volume := ((memLp_torusGridKernel_all hL k 2).sub
        (memLp_torusGreen hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num))).norm.integrable_sq
  have hm := (integrable_meshWeight hh).const_mul B
  calc
    _ ≤ ∫ y in periodCell L, B * meshWeight (periodMesh L k) y := by
      refine integral_mono_ae hi hm.integrableOn ?_
      filter_upwards [periodCell_ae_interior L, (volume.restrict (periodCell L)).ae_ne (0 : R3)]
        with y hy hn
      exact hB L hL k y hy hn
    _ ≤ ∫ y, B * meshWeight (periodMesh L k) y :=
      setIntegral_le_integral hm (Eventually.of_forall fun y ↦ mul_nonneg hb.le (meshWeight_nonneg _ y))
    _ = _ := by rw [integral_const_mul, integral_meshWeight hh, ← mul_assoc B]

end SeedCore.V5.B8Delta
