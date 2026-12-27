import SeedCore.V5.Green.B8DeltaIntegerInterior
import SeedCore.V5.Green.B8DeltaIntegerMonotone

/-!
One lattice difference of the error relative to the free-space kernel
decays to fourth order. The extra power comes from the interior estimate
and the consistency error in the Poisson equation.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

def infiniteDefect := infiniteGreen - green ∘ integerPoint

theorem infiniteDefect_lap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : Z3, 2 ≤ ‖integerPoint m‖ →
      |integerLap infiniteDefect m| ≤ B / (‖integerPoint m‖ + 1) ^ 5 := by
  obtain ⟨B, hb, hB⟩ := freeStencil_green_far
  refine ⟨B, hb, ?_⟩
  intro m hm
  have hn : m ≠ 0 := by
    intro he
    rw [he, integerPoint_zero, norm_zero] at hm
    norm_num at hm
  rw [infiniteDefect, integerLap_sub, infiniteGreen_lap, integerSource, ite_eq_right hn, zero_sub,
    abs_neg, integerLap_comp_point]
  simpa only [one_pow, mul_one] using hB 1 one_pos (integerPoint m) (by linarith)

theorem integerStep_infiniteDefect :
    ∃ C : ℝ, 0 < C ∧ ∀ m : Z3, ∀ a : Fin 3,
      |integerStep a infiniteDefect m| ≤ C / (‖integerPoint m‖ + 1) ^ 4 := by
  obtain ⟨B, hb, hB⟩ := integerStep_interior
  obtain ⟨D, hd, hD⟩ := infiniteGreen_coulomb_bound
  obtain ⟨E, he, hE⟩ := infiniteDefect_lap
  let M := 1 + 8 * D + 32 * E
  have hm : 0 < M := by unfold M; positivity
  refine ⟨B * M, by positivity, ?_⟩
  intro m a
  let R := ‖integerPoint m‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hv (j : Z3) (hj : R / 2 ≤ ‖integerPoint j‖ + 1) :
      |infiniteDefect j| ≤ M / R ^ 3 := by
    calc
      _ ≤ D / (‖integerPoint j‖ + 1) ^ 3 := hD j
      _ ≤ D / (R / 2) ^ 3 := div_le_div_of_nonneg_left hd (by positivity)
        (pow_le_pow_left₀ (by positivity) hj _)
      _ = 8 * D / R ^ 3 := by rw [div_pow, div_div_eq_mul_div, mul_comm D]; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (by unfold M; linarith) (by positivity)
  have ht : R / 2 ≤ ‖integerPoint (m + integerAxis a)‖ + 1 := by
    rw [integerPoint_add_axis]
    have hu := norm_sub_le (integerPoint m + axes a) (axes a)
    rw [add_sub_cancel_right, axes.orthonormal.norm_eq_one] at hu
    unfold R
    linarith [norm_nonneg (integerPoint m + axes a)]
  refine (hB R (M / R ^ 3) hr (by positivity) infiniteDefect m a
    (hv m (half_le_self hr.le)) (hv _ ht) ?_).trans_eq (by
      change B * (M / R ^ 3) / R = B * M / R ^ 4
      rw [← mul_div_assoc, div_div, ← pow_succ])
  intro hs n hn
  have hj : R / 2 ≤ ‖integerPoint (m + n)‖ + 1 := by
    rw [integerPoint_add]
    have hu := norm_sub_le (integerPoint m + integerPoint n) (integerPoint n)
    rw [add_sub_cancel_right] at hu
    unfold R at hn ⊢
    linarith
  refine ⟨hv _ hj, ?_⟩
  calc
    _ ≤ E / (‖integerPoint (m + n)‖ + 1) ^ 5 := hE _ (by linarith)
    _ ≤ E / (R / 2) ^ 5 := div_le_div_of_nonneg_left he (by positivity)
      (pow_le_pow_left₀ (by positivity) hj _)
    _ = 32 * E / R ^ 5 := by rw [div_pow, div_div_eq_mul_div, mul_comm E]; norm_num
    _ ≤ M / R ^ 5 := div_le_div_of_nonneg_right (by unfold M; linarith) (by positivity)
    _ = _ := by rw [div_div, ← pow_add]

theorem axisDrop_green_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m : Z3, ∀ a : Fin 3,
      |axisDrop a m - (green (integerPoint m) - green (integerPoint m + axes a))| ≤
        C / (‖integerPoint m‖ + 1) ^ 4 := by
  obtain ⟨C, hc, hC⟩ := integerStep_infiniteDefect
  refine ⟨C, hc, ?_⟩
  intro m a
  have he := hC m a
  rw [integerStep, abs_sub_comm, infiniteDefect, Pi.sub_apply, Pi.sub_apply, Function.comp_apply,
    Function.comp_apply, integerPoint_add_axis] at he
  refine le_trans (le_of_eq ?_) he
  rw [axisDrop]
  congr 1
  abel

end SeedCore.V5.B8Delta
