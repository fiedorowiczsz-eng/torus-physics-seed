import SeedCore.V5.Green.B8DeltaBase
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
Taylor's theorem for coordinate lines. Two third-order polynomials
cancel at opposite displacements, leaving an explicit fourth-order error.
-/

set_option autoImplicit false

noncomputable section

open Set InnerProductSpace Laplacian

namespace SeedCore.V5.B8Delta

theorem taylor_three_formula {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {h : ℝ} (hh : h ≠ 0) :
    taylorWithinEval f 3 (uIcc 0 h) 0 h =
      f 0 + h * iteratedDeriv 1 f 0 + h ^ 2 / 2 * iteratedDeriv 2 f 0 +
        h ^ 3 / 6 * iteratedDeriv 3 f 0 := by
  have he (n : ℕ) (hn : n ≤ 4) :
      iteratedDerivWithin n f (uIcc 0 h) 0 = iteratedDeriv n f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hh.symm)
      (hf.of_le (by exact_mod_cast hn)).contDiffAt left_mem_uIcc
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
    taylor_within_zero_eval, he 1 (by decide), he 2 (by decide), he 3 (by decide)]
  norm_num [Nat.factorial, smul_eq_mul]
  ring

theorem centered_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {M : ℝ}
    (hM : ∀ t, ‖iteratedDeriv 4 f t‖ ≤ M) {h : ℝ} (hh : 0 < h) :
    |2 * f 0 - f h - f (-h) + h ^ 2 * iteratedDeriv 2 f 0| ≤ M * h ^ 4 / 12 := by
  obtain ⟨s, _, h₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 3) hh.ne hf.contDiffOn
  obtain ⟨t, _, h₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 3) (neg_ne_zero.mpr hh.ne').symm hf.contDiffOn
  rw [taylor_three_formula hf hh.ne'] at h₁
  rw [taylor_three_formula hf (neg_ne_zero.mpr hh.ne')] at h₂
  norm_num [Nat.factorial] at h₁ h₂
  have hs := hM s
  have ht := hM t
  rw [Real.norm_eq_abs, abs_le] at hs ht
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ h ^ 4),
      mul_le_mul_of_nonneg_right ht.2 (by positivity : 0 ≤ h ^ 4)]
  · linarith [mul_le_mul_of_nonneg_right hs.1 (by positivity : 0 ≤ h ^ 4),
      mul_le_mul_of_nonneg_right ht.1 (by positivity : 0 ≤ h ^ 4)]

variable {φ : R3 → ℝ}

theorem derivative_along_line (hφ : ContDiff ℝ 4 φ) (x v : R3) (t : ℝ)
    {j : ℕ} (hj : j ≤ 4) :
    iteratedDeriv j (fun s : ℝ ↦ φ (x + s • v)) t =
      iteratedFDeriv ℝ j φ (x + t • v) (fun _ ↦ v) := by
  let L : ℝ →L[ℝ] R3 := ContinuousLinearMap.toSpanSingleton ℝ v
  have hf : ContDiff ℝ 4 (fun y ↦ φ (x + y)) := by fun_prop
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ j ((fun y ↦ φ (x + y)) ∘ L) t (fun _ ↦ 1) = _
  rw [L.iteratedFDeriv_comp_right hf t (by exact_mod_cast hj),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [L]

theorem fourth_derivative_bound (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M := by
  have hK : HasCompactSupport (iteratedFDeriv ℝ 4 φ) := hc.iteratedFDeriv 4
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuous (hφ.continuous_iteratedFDeriv (by norm_num))
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem centered_taylor_axis (hφ : ContDiff ℝ 4 φ) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M) {h : ℝ} (hh : 0 < h)
    (x v : R3) (hv : ‖v‖ = 1) :
    |2 * φ x - φ (x + h • v) - φ (x - h • v) +
      h ^ 2 * iteratedFDeriv ℝ 2 φ x ![v, v]| ≤ M * h ^ 4 / 12 := by
  let f := fun t : ℝ ↦ φ (x + t • v)
  have hf : ContDiff ℝ 4 f := by unfold f; fun_prop
  have hb (t : ℝ) : ‖iteratedDeriv 4 f t‖ ≤ M := by
    unfold f
    rw [derivative_along_line hφ _ _ _ le_rfl]
    refine ((iteratedFDeriv ℝ 4 φ (x + t • v)).le_opNorm _).trans ?_
    simpa [hv] using hM (x + t • v)
  have he := centered_taylor_bound hf hb hh
  have hvv : (fun _ : Fin 2 ↦ v) = ![v, v] := by funext i; fin_cases i <;> rfl
  unfold f at he
  rw [derivative_along_line hφ x v 0 (by decide : 2 ≤ 4), hvv] at he
  simpa only [zero_smul, add_zero, neg_smul, sub_eq_add_neg] using he

end SeedCore.V5.B8Delta
