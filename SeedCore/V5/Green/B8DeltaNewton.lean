import SeedCore.V5.Green.B8DeltaWeak
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
The free-space Newton operator inverts the positive Laplacian in both
orders on compactly supported C² data. In one order this produces a
classical C² solution, with all differentiations justified by convolution.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ContinuousLinearMap InnerProductSpace Laplacian
open scoped Convolution

namespace SeedCore.V5.B8Delta

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : R3 → F}

/-- Free-space potential of a charge density. -/
def newton (φ : R3 → F) : R3 → F := green ⋆[lsmul ℝ ℝ] φ

theorem newton_eq (φ : R3 → F) (x : R3) :
    newton φ x = ∫ y, green (y - x) • φ y := by
  unfold newton
  rw [convolution_lsmul_swap]
  apply integral_congr_ae
  filter_upwards with y
  change green (x - y) • φ y = green (y - x) • φ y
  unfold green
  rw [norm_sub_rev]

theorem integrable_newton (hφ : Continuous φ) (hc : HasCompactSupport φ) (x : R3) :
    Integrable (fun y ↦ green y • φ (x - y)) volume :=
  hc.convolutionExists_right (lsmul ℝ ℝ) green_locallyIntegrable hφ x

theorem newton_contDiff (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ 2 (newton φ) :=
  hc.contDiff_convolution_right (n := 2) (lsmul ℝ ℝ) green_locallyIntegrable hφ

theorem along_newton (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : R3) :
    along v (newton φ) = newton (along v φ) := by
  funext x
  let L : ℝ →L[ℝ] F →L[ℝ] F := lsmul ℝ ℝ
  change fderiv ℝ (green ⋆[L] φ) x v = _
  rw [(hc.hasFDerivAt_convolution_right L green_locallyIntegrable hφ x).fderiv,
    convolution_precompR_apply L green_locallyIntegrable (hc.fderiv ℝ)
      (hφ.continuous_fderiv one_ne_zero)]
  rfl

theorem newton_laplacian_comm (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Δ (newton φ) = newton (Δ φ) := by
  funext x
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_sum_along b (newton_contDiff hφ hc).contDiffAt]
  have he (v : R3) : along v (along v (newton φ)) =
      newton (along v (along v φ)) := by
    rw [along_newton (hφ.of_le (by norm_num)) hc,
      along_newton (along_contDiff hφ v) (along_compact hc v)]
  simp_rw [he]
  have htrace : Δ φ = fun y ↦ ∑ i, along (b i) (along (b i) φ) y :=
    funext fun _ ↦ laplacian_eq_sum_along b hφ.contDiffAt
  rw [htrace]
  simp only [newton, convolution_lsmul, Finset.smul_sum]
  exact (integral_finsetSum _ (fun i _ ↦ integrable_newton
    (along_continuous (along_contDiff hφ (b i)) (b i))
    (along_compact (along_compact hc (b i)) (b i)) x)).symm

theorem newton_neg_laplacian [CompleteSpace F]
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    newton (-(Δ φ)) = φ := by
  funext x
  rw [newton_eq]
  exact integral_green_shift_neg_laplacian x hφ hc

/-- Poisson's equation for the actual classical C² volume potential. -/
theorem poisson_newton [CompleteSpace F] (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ 2 (newton φ) ∧ -(Δ (newton φ)) = φ := by
  refine ⟨newton_contDiff hφ hc, ?_⟩
  rw [newton_laplacian_comm hφ hc]
  calc
    _ = newton (-(Δ φ)) := by
      funext x
      simp only [newton_eq, Pi.neg_apply, smul_neg, integral_neg]
    _ = _ := newton_neg_laplacian hφ hc

end SeedCore.V5.B8Delta
