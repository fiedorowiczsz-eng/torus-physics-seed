import SeedCore.V5.Green.B8DeltaTorusStrong
import SeedCore.V5.Green.B8DeltaTorusMesh
import SeedCore.V5.Green.B8DeltaSecondOrder

/-!
Identification of the strong limit. The mean is exactly zero and the
source is the unit Dirac mass minus the uniform background of density
L⁻³. The identity holds on every periodic C² test on the Euclidean lift.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f φ : R3 → ℝ}

theorem integrable_torusGreen (hL : 0 < L) :
    IntegrableOn (torusGreen L) (periodCell L) volume :=
  memLp_one_iff_integrable.mp (memLp_torusGreen hL one_ne_zero ENNReal.one_ne_top (by norm_num))

theorem integrable_torusGreen_mul (hL : 0 < L) (hf : Continuous f) :
    IntegrableOn (fun y ↦ torusGreen L y * f y) (periodCell L) volume := by
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : R3) L).exists_bound_of_continuousOn hf.continuousOn
  refine ((integrable_torusGreen hL).norm.mul_const C).mono'
    ((torusGreen_measurable hL).mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hc y (periodCell_subset_closedBall L hy)) (norm_nonneg _)

/-- Pairing with any continuous function restricted to the fundamental cube.
The function need not agree across opposite faces. -/
theorem sampledPotential_torus_limit (hL : 0 < L) (hf : Continuous f) :
    Tendsto (fun k ↦ sampledPotential k (periodMesh L k) f) atTop
      (𝓝 (∫ y in periodCell L, torusGreen L y * f y)) := by
  obtain ⟨C, _, hb⟩ := periodTest_bound hL hf
  let F := fun (k : ℕ) y ↦ torusGridKernel L k y * periodTest L k f y
  have hi : IntegrableOn torusMajorant (periodCell L) volume :=
    memLp_one_iff_integrable.mp
      (memLp_torusMajorant L one_ne_zero ENNReal.one_ne_top (by norm_num))
  have hm (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (periodCell L)) :=
    ((measurable_periodField L k _).mul (measurable_periodField L k _)).aestronglyMeasurable
  have he (k : ℕ) : ∀ᵐ y ∂volume.restrict (periodCell L), ‖F k y‖ ≤ torusMajorant y * C := by
    filter_upwards [ae_restrict_mem (measurableSet_periodCell L), torusGridKernel_domination hL k]
      with y hy hk
    rw [show F k y = torusGridKernel L k y * periodTest L k f y from rfl, norm_mul]
    exact mul_le_mul hk (hb k y hy) (norm_nonneg _) ((norm_nonneg _).trans hk)
  have ht := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun y ↦ torusGreen L y * f y) (fun y ↦ torusMajorant y * C) hm
    (hi.mul_const C) he (by
      filter_upwards [ae_restrict_mem (measurableSet_periodCell L), torusGridKernel_tendsto_ae hL]
        with y hy hk
      exact hk.mul (periodTest_tendsto hL hf hy))
  simpa only [F, torusGridKernel_integral hL] using ht

theorem torusGreen_zero_mean (hL : 0 < L) : (∫ y in periodCell L, torusGreen L y) = 0 := by
  have ht := sampledPotential_torus_limit hL (f := fun _ ↦ (1 : ℝ)) continuous_const
  have he (k : ℕ) : sampledPotential k (periodMesh L k) (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [← torusSample_zero]
    exact torusSample_const hL k 1 0
  simp only [he, mul_one] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem torusGreen_neg_laplacian (hL : 0 < L) (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 2 φ) :
    (∫ y in periodCell L, torusGreen L y * (-(Δ φ y))) = φ 0 - periodMean L φ := by
  have h₁ := tendsto_const_nhds (x := φ 0) |>.sub (period_gridMean_limit hL hφ.continuous)
  have h₂ := sampledPotential_torus_limit hL (f := fun y ↦ -(Δ φ y)) (laplacian_continuous hφ).neg
  have ht := periodic_stencil_defect_tendsto hL hp hφ
  simp only [gridPair_eq _ (periodMesh_pos hL _)] at ht
  exact (sub_eq_zero.mp (tendsto_nhds_unique (h₁.sub h₂) ht)).symm

/-- Weak Green equation, including the normalization on the physical torus. -/
theorem torus_fundamental_solution (hL : 0 < L) :
    IntegrableOn (torusGreen L) (periodCell L) volume ∧
    (∫ y in periodCell L, torusGreen L y) = 0 ∧
    ∀ ψ : R3 → ℝ, cubePeriodic L ψ → ContDiff ℝ 2 ψ →
      IntegrableOn (fun y ↦ torusGreen L y * (-(Δ ψ y))) (periodCell L) volume ∧
      (∫ y in periodCell L, torusGreen L y * (-(Δ ψ y))) =
        ψ 0 - (∫ y in periodCell L, ψ y) / L ^ 3 :=
  ⟨integrable_torusGreen hL, torusGreen_zero_mean hL, fun _ hp hψ ↦
    ⟨integrable_torusGreen_mul hL (laplacian_continuous hψ).neg,
      torusGreen_neg_laplacian hL hp hψ⟩⟩

theorem torusPotential_formula (hL : 0 < L) (hf : Continuous f) (x : R3) :
    torusPotential L f x = ∫ y in periodCell L, torusGreen L y * f (y + x) :=
  (sampledPotential_torus_limit hL (f := fun y ↦ f (y + x)) (by fun_prop)).limUnder_eq

theorem torusPotential_periodic (hL : 0 < L) (hp : cubePeriodic L f) (hf : Continuous f) :
    cubePeriodic L (torusPotential L f) := by
  intro a x
  rw [torusPotential_formula hL hf, torusPotential_formula hL hf]
  simp_rw [← add_assoc, hp a _]

theorem torusPotential_neg_laplacian (hL : 0 < L) (hp : cubePeriodic L φ)
    (hφ : ContDiff ℝ 2 φ) :
    torusPotential L (-(Δ φ)) = periodNormalized L φ := by
  funext x
  have h := torusGreen_neg_laplacian hL (hp.translate x) (by fun_prop)
  rw [zero_add, periodMean_translate hL hp hφ.continuous x] at h
  rw [torusPotential_formula hL (laplacian_continuous hφ).neg]
  simpa only [Pi.neg_apply, periodNormalized, Pi.sub_apply, laplacian_translate] using h

end SeedCore.V5.B8Delta
