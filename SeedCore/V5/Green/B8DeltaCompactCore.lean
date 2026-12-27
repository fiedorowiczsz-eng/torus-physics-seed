import SeedCore.V5.Green.B8DeltaLocalSplit
import SeedCore.V5.Green.B8DeltaNewton

/-!
Localized inverse of the Euclidean Laplacian. This compact potential
recovers a given density up to a superposition of smooth spherical shells.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ContinuousLinearMap InnerProductSpace Laplacian
open scoped Convolution

namespace SeedCore.V5.B8Delta

variable {R : ℝ} {f : R3 → ℝ}

def compactCore (R : ℝ) (f : R3 → ℝ) : R3 → ℝ := localPole R ⋆[lsmul ℝ ℝ] f

def shellAverage (R : ℝ) (f : R3 → ℝ) (z : R3) := ∫ y, shellSource R (z - y) * f y

theorem compactCore_contDiff (hR : 0 < R) (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ContDiff ℝ 4 (compactCore R f) :=
  hc.contDiff_convolution_right (n := 4) (lsmul ℝ ℝ) (localPole_integrable hR).locallyIntegrable hf

theorem compactCore_zero (hR : 0 < R) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (x : R3) (hx : 4 * R ≤ ‖x‖) : compactCore R f x = 0 := by
  rw [compactCore, convolution_lsmul_swap]
  refine integral_eq_zero_of_ae ?_
  filter_upwards with y
  rw [Pi.zero_apply]
  by_cases hy : R ≤ ‖y‖
  · rw [hs _ hy, smul_zero]
  · rw [localPole_outer hR (by linarith [norm_sub_norm_le x y] : 2 * R < ‖x - y‖), zero_smul]

theorem compactCore_compact (hR : 0 < R) (hs : ∀ y, R ≤ ‖y‖ → f y = 0) :
    HasCompactSupport (compactCore R f) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (4 * R))
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h ↦ hy (compactCore_zero hR hs y h.le)

theorem along_compactCore (hR : 0 < R) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : R3) : along v (compactCore R f) = compactCore R (along v f) := by
  funext x
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hi := (localPole_integrable hR).locallyIntegrable
  change fderiv ℝ (localPole R ⋆[A] f) x v = _
  rw [(hc.hasFDerivAt_convolution_right A hi hf x).fderiv,
    convolution_precompR_apply A hi (hc.fderiv ℝ) (hf.continuous_fderiv one_ne_zero)]
  rfl

theorem compactCore_laplacian (hR : 0 < R) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Δ (compactCore R f) = compactCore R (Δ f) := by
  have hi := (localPole_integrable hR).locallyIntegrable
  have hd : ContDiff ℝ 2 (compactCore R f) :=
    hc.contDiff_convolution_right (n := 2) (lsmul ℝ ℝ) hi hf
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  funext x
  rw [laplacian_eq_sum_along b hd.contDiffAt]
  have he (v : R3) : along v (along v (compactCore R f)) =
      compactCore R (along v (along v f)) := by
    rw [along_compactCore hR (hf.of_le (by norm_num)) hc,
      along_compactCore hR (along_contDiff hf v) (along_compact hc v)]
  have htrace : Δ f = fun y ↦ ∑ i, along (b i) (along (b i) f) y :=
    funext fun _ ↦ laplacian_eq_sum_along b hf.contDiffAt
  simp_rw [he]
  simp only [htrace, compactCore, convolution_lsmul, Finset.smul_sum]
  have hu (i : Fin 3) : Integrable (fun y ↦ localPole R y •
      along (b i) (along (b i) f) (x - y)) volume :=
    (along_compact (along_compact hc (b i)) (b i)).convolutionExists_right
      (lsmul ℝ ℝ) hi (along_continuous (along_contDiff hf (b i)) (b i)) x
  exact (integral_finsetSum _ (fun i _ ↦ hu i)).symm

theorem laplacian_reverse_shift (hf : ContDiff ℝ 2 f) (x y : R3) :
    Δ (fun z ↦ f (x - z)) y = Δ f (x - y) := by
  have he : (fun z ↦ f (x - z)) = fun z ↦ f ((-1 : ℝ) • z + x) := by
    funext z
    rw [neg_one_smul, add_comm, sub_eq_add_neg]
  have hd : ContDiff ℝ 2 (fun z ↦ f (z + x)) := by fun_prop
  rw [he, laplacian_dilation hd, laplacian_translate, neg_one_smul, add_comm (-y)]
  norm_num [sub_eq_add_neg]

theorem compactCore_poisson (hR : 0 < R) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    -(Δ (compactCore R f)) = f + shellAverage R f := by
  funext x
  have hd : ContDiff ℝ 2 (fun y ↦ f (x - y)) := by fun_prop
  have he := localPole_test hR hd
  rw [Pi.neg_apply, compactCore_laplacian hR hf hc, compactCore, convolution_lsmul,
    Pi.add_apply, shellAverage, ← integral_sub_left_eq_self (fun y ↦ shellSource R (x - y) * f y)
      volume x]
  simpa only [smul_eq_mul, laplacian_reverse_shift hf, mul_neg, integral_neg,
    sub_zero, sub_sub_cancel] using he

theorem compactCore_decomposition (hR : 0 < R) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    f = -(Δ (compactCore R f)) - shellAverage R f := by
  rw [compactCore_poisson hR hf hc, add_sub_cancel_right]

end SeedCore.V5.B8Delta
