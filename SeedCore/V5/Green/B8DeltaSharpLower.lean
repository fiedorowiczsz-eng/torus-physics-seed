import SeedCore.V5.Green.B8DeltaResolution

/-!
A uniform lower bound for all periods and all resolutions. The
sub-ball used in the estimate fits every cell scale, since its radius
is a fixed fraction of a single mesh width.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Real
open scoped ENNReal

namespace SeedCore.V5.B8Delta

theorem torusGridKernel_L2_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, c * periodMesh L k ≤
      ∫ y in periodCell L, ‖torusGridKernel L k y - torusGreen L y‖ ^ 2 := by
  obtain ⟨A, hA, hu⟩ := torusGreen_window (by positivity : 0 < 1 / (8 * π))
  have ha : 0 < A := by linarith
  let t := 96 * π / (A + 96 * π)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨t / (6144 * π ^ 2), by positivity, ?_⟩
  intro L hL k
  let h := periodMesh L k
  have hh : 0 < h := periodMesh_pos hL k
  have hs : h ≤ L := by
    have he := periodMesh_width L k
    change ((k : ℝ) + 1) * h = L at he
    exact le_trans (le_mul_of_one_le_left hh.le (by simp : (1 : ℝ) ≤ k + 1)) he.le
  have hd (y : R3) (hy : y ∈ ball (0 : R3) (t * h / (96 * π))) : A * ‖y‖ < L := by
    have he := mem_ball_zero_iff.mp hy
    rw [show t * h / (96 * π) = h / (A + 96 * π) by unfold t; field_simp] at he
    have hw := (lt_div_iff₀' (by positivity : 0 < A + 96 * π)).mp he
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos] : A ≤ A + 96 * π)
      (norm_nonneg y)) (hw.trans_le hs)
  rw [div_mul_eq_mul_div]
  refine kernel_resolution_integral (mul_pos ht hh)
    (fun y hy ↦ mem_periodCell_of_abs_lt (mem_period_window hA (hd y hy))) ?_ ?_
    ((memLp_torusGridKernel_all hL k 2).sub
      (memLp_torusGreen hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num)))
  · intro y hy
    obtain ⟨i, _, he⟩ := periodField_node hL k hy
    rw [torusGridKernel, he, scaledGreen, abs_div, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right (pointGreen_bound k i) hh.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_of_le_one_left hh.le ht'))
  · intro y hy hn
    have he := (abs_le.mp (hu L y hn (hd y hy))).1
    rw [show green y = (1 / (4 * π)) / ‖y‖ by unfold green; ring,
      div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith [show (1 : ℝ) / (4 * π) = 2 * (1 / (8 * π)) by ring]

end SeedCore.V5.B8Delta
