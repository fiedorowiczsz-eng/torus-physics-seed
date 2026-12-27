import SeedCore.V5.Green.B8DeltaTaylor

/-!
Taylor's theorem for the potential drop across a centered edge. The
second derivatives cancel exactly, leaving a cubic error before division
by the length of the edge.
-/

set_option autoImplicit false

noncomputable section

open Set

namespace SeedCore.V5.B8Delta

theorem taylor_two_formula {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {h : ℝ} (hh : h ≠ 0) :
    taylorWithinEval f 2 (uIcc 0 h) 0 h =
      f 0 + h * iteratedDeriv 1 f 0 + h ^ 2 / 2 * iteratedDeriv 2 f 0 := by
  have he (n : ℕ) (hn : n ≤ 4) :
      iteratedDerivWithin n f (uIcc 0 h) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hh.symm)
      (hf.of_le (by exact_mod_cast hn)).contDiffAt left_mem_uIcc
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
    he 1 (by decide), he 2 (by decide)]
  norm_num [Nat.factorial, smul_eq_mul]
  left
  ring

theorem edge_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {M : ℝ}
    (hM : ∀ t, ‖iteratedDeriv 3 f t‖ ≤ M) {h : ℝ} (hh : 0 < h) :
    |f (-h) - f h + 2 * h * iteratedDeriv 1 f 0| ≤ M * h ^ 3 / 3 := by
  have hf₃ : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  obtain ⟨s, _, h₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) hh.ne hf₃.contDiffOn
  obtain ⟨t, _, h₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) (neg_ne_zero.mpr hh.ne').symm hf₃.contDiffOn
  rw [taylor_two_formula hf hh.ne'] at h₁
  rw [taylor_two_formula hf (neg_ne_zero.mpr hh.ne')] at h₂
  norm_num [Nat.factorial] at h₁ h₂
  have hs := hM s
  have ht := hM t
  rw [Real.norm_eq_abs, abs_le] at hs ht
  rw [abs_le, iteratedDeriv_one]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ h ^ 3),
      mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ h ^ 3)]
  · linarith [mul_le_mul_of_nonneg_right hs.1 (by positivity : 0 ≤ h ^ 3),
      mul_le_mul_of_nonneg_right ht.1 (by positivity : 0 ≤ h ^ 3)]

theorem edge_taylor_axis {φ : R3 → ℝ} (hφ : ContDiff ℝ 4 φ) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M) {h : ℝ} (hh : 0 < h)
    (x v : R3) (hv : ‖v‖ = 1) :
    |φ (x - h • v) - φ (x + h • v) + 2 * h * fderiv ℝ φ x v| ≤ M * h ^ 3 / 3 := by
  let f := fun t : ℝ ↦ φ (x + t • v)
  have hf : ContDiff ℝ 4 f := by unfold f; fun_prop
  have hb (t : ℝ) : ‖iteratedDeriv 3 f t‖ ≤ M := by
    unfold f
    rw [derivative_along_line hφ _ _ _ (by decide : 3 ≤ 4)]
    refine ((iteratedFDeriv ℝ 3 φ (x + t • v)).le_opNorm _).trans ?_
    simpa [hv] using hM (x + t • v)
  have he := edge_taylor_bound hf hb hh
  unfold f at he
  rw [derivative_along_line hφ x v 0 (by decide : 1 ≤ 4), iteratedFDeriv_one_apply] at he
  simpa only [zero_smul, add_zero, neg_smul, sub_eq_add_neg] using he

end SeedCore.V5.B8Delta
