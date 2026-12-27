import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Two integrations by parts for the classical Laplacian. Compact support
is required only on the test function, and only two derivatives are used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory InnerProductSpace Laplacian

namespace SeedCore.V5.B8Delta

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : E → F} {f : E → ℝ}

/-- Differentiation along a constant vector, using the Fréchet derivative. -/
def along (v : E) (φ : E → F) (x : E) : F := fderiv ℝ φ x v

theorem along_contDiff (hφ : ContDiff ℝ 2 φ) (v : E) :
    ContDiff ℝ 1 (along v φ) :=
  (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem along_continuous (hφ : ContDiff ℝ 1 φ) (v : E) :
    Continuous (along v φ) :=
  (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem along_compact (hc : HasCompactSupport φ) (v : E) :
    HasCompactSupport (along v φ) :=
  hc.fderiv_apply ℝ v

theorem along_twice_eq (v x : E) (hφ : ContDiffAt ℝ 2 φ x) :
    along v (along v φ) x = iteratedFDeriv ℝ 2 φ x ![v, v] := by
  have hd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold along
  rw [fderiv_clm_apply hd (differentiableAt_const v), iteratedFDeriv_two_apply]
  simp

variable [FiniteDimensional ℝ E]

/-- Trace in an arbitrary orthonormal basis. -/
theorem laplacian_eq_sum_along {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    Δ φ x = ∑ i, along (b i) (along (b i) φ) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
  exact Finset.sum_congr rfl fun i _ ↦ (along_twice_eq (b i) x hφ).symm

theorem laplacian_continuous (hφ : ContDiff ℝ 2 φ) : Continuous (Δ φ) := by
  let b := stdOrthonormalBasis ℝ E
  have h : Δ φ = fun x ↦ ∑ i, along (b i) (along (b i) φ) x :=
    funext fun _ ↦ laplacian_eq_sum_along b hφ.contDiffAt
  rw [h]
  exact continuous_finsetSum _ fun i _ ↦ along_continuous (along_contDiff hφ _) _

theorem laplacian_compact (hc : HasCompactSupport φ) : HasCompactSupport (Δ φ) := by
  apply hc.mono'
  intro x hx
  by_contra hn
  have he : φ =ᶠ[nhds x] (fun _ ↦ (0 : F)) := notMem_tsupport_iff_eventuallyEq.mp hn
  have hz := (laplacian_congr_nhds he).eq_of_nhds
  exact hx (by simpa using hz)

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integrable_smul_test (hf : Continuous f) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : Integrable (fun x ↦ f x • φ x) μ :=
  hf.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc

theorem integral_smul_along (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (v : E) :
    (∫ x, f x • along v φ x ∂μ) = -∫ x, along v f x • φ x ∂μ :=
  integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := f) (g := φ) (v := v)
    (integrable_smul_test (along_continuous hf v) hφ.continuous hc)
    (integrable_smul_test hf.continuous (along_continuous hφ v) (along_compact hc v))
    (integrable_smul_test hf.continuous hφ.continuous hc)
    (fun x _ ↦ hf.differentiable_one x) (fun x _ ↦ hφ.differentiable_one x)

theorem integral_smul_along_twice (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (v : E) :
    (∫ x, f x • along v (along v φ) x ∂μ) = ∫ x, along v (along v f) x • φ x ∂μ := by
  rw [integral_smul_along (hf.of_le (by norm_num)) (along_contDiff hφ v) (along_compact hc v),
    integral_smul_along (along_contDiff hf v) (hφ.of_le (by norm_num)) hc, neg_neg]

/-- Green's identity without boundary terms, for compactly supported tests. -/
theorem integral_smul_laplacian (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    (∫ x, f x • Δ φ x ∂μ) = ∫ x, Δ f x • φ x ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  have h₁ : ∀ x, Δ φ x = ∑ i, along (b i) (along (b i) φ) x :=
    fun _ ↦ laplacian_eq_sum_along b hφ.contDiffAt
  have h₂ : ∀ x, Δ f x = ∑ i, along (b i) (along (b i) f) x :=
    fun _ ↦ laplacian_eq_sum_along b hf.contDiffAt
  simp_rw [h₁, h₂, Finset.smul_sum, Finset.sum_smul]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ integral_smul_along_twice hf hφ hc (b i)
  · exact fun i _ ↦ integrable_smul_test (along_continuous (along_contDiff hf _) _)
      hφ.continuous hc
  · exact fun i _ ↦ integrable_smul_test hf.continuous (along_continuous (along_contDiff hφ _) _)
      (along_compact (along_compact hc _) _)

end SeedCore.V5.B8Delta
