import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-! # Jednoznaczność przepływu generowanego przez stałą macierz zespoloną -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι]

/-- Reguła Leibniza dla krzywej macierzy działającej na krzywą kolumn. -/
theorem hasDerivAt_mulVec {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ}
    {v : ℝ → ι → ℂ} {v' : ι → ℂ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  let act : Matrix ι ι ℂ →L[ℝ] (ι → ℂ) →L[ℝ] (ι → ℂ) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))
  exact (act.hasFDerivAt.comp_hasDerivAt t hM).clm_apply hv

variable [DecidableEq ι]

/-- Równanie ewolucji kolumny pod działaniem eksponenty. -/
theorem hasDerivAt_exp_mulVec (M : Matrix ι ι ℂ) (v : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • M) *ᵥ v)
      (M *ᵥ exp (t • M) *ᵥ v) t := by
  have h := hasDerivAt_mulVec (hasDerivAt_exp_smul_const' M t) (hasDerivAt_const t v)
  rw [mulVec_zero, add_zero, ← mulVec_mulVec] at h
  exact h

/-- Każde globalne rozwiązanie v' = M v jest dane eksponentą macierzową.
Różniczkujemy exp(−tM)v(t), bez zamiany kolejności czynników. -/
theorem eq_exp_mulVec_of_hasDerivAt (M : Matrix ι ι ℂ) (v : ℝ → ι → ℂ)
    (h : ∀ t, HasDerivAt v (M *ᵥ v t) t) (t : ℝ) :
    v t = exp (t • M) *ᵥ v 0 := by
  let w : ℝ → ι → ℂ := fun s => exp (s • (-M)) *ᵥ v s
  have hw (s : ℝ) : HasDerivAt w 0 s := by
    have d := hasDerivAt_mulVec (hasDerivAt_exp_smul_const (-M) s) (h s)
    rw [mul_neg, neg_mulVec, mulVec_mulVec, neg_add_cancel] at d
    exact d
  have hc : w t = w 0 := is_const_of_deriv_eq_zero (fun s => (hw s).differentiableAt)
    (fun s => (hw s).deriv) t 0
  have he := congrArg (fun x => exp (t • M) *ᵥ x) hc
  change exp (t • M) *ᵥ exp (t • (-M)) *ᵥ v t =
    exp (t • M) *ᵥ exp ((0 : ℝ) • (-M)) *ᵥ v 0 at he
  rw [zero_smul, exp_zero, one_mulVec, mulVec_mulVec, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • M)).neg_right,
    add_neg_cancel, exp_zero, one_mulVec] at he
  exact he

end SeedCore.V5.B6Spin
end
