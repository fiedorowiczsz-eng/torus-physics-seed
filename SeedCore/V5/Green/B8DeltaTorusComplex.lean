import SeedCore.V5.Green.B8DeltaTorusIdentity
import SeedCore.V5.Green.B8DeltaComplex
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
Banach-valued periodic tests and the complex-linear pairing with the
atomic measures at fixed period. Differentiability is always over ℝ.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : R3 → F}

theorem integrable_torusGreen_smul (hL : 0 < L) (hf : Continuous φ) :
    IntegrableOn (fun y ↦ torusGreen L y • φ y) (periodCell L) volume := by
  refine (integrable_torusGreen_mul hL hf.norm).norm.mono'
    ((torusGreen_measurable hL).smul hf.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, norm_mul, norm_norm]

/-- Every periodic C² test with values in a real Banach space is allowed. -/
theorem torusGreen_smul_neg_laplacian [CompleteSpace F] (hL : 0 < L)
    (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 2 φ) :
    (∫ y in periodCell L, torusGreen L y • (-(Δ φ y))) =
      φ 0 - (1 / L ^ 3) • (∫ y in periodCell L, φ y) := by
  have hi : IntegrableOn (fun y ↦ torusGreen L y • (-(Δ φ y))) (periodCell L) volume :=
    integrable_torusGreen_smul hL (laplacian_continuous hφ).neg
  have hi' : IntegrableOn φ (periodCell L) volume :=
    (hφ.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) L)).mono_set
      (periodCell_subset_closedBall L)
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro g
  have hg : cubePeriodic L (g ∘ φ) := fun a y ↦ congrArg g (hp a y)
  have he := torusGreen_neg_laplacian hL hg (g.contDiff.comp hφ)
  rw [map_sub, map_smul, ← g.integral_comp_comm hi', ← g.integral_comp_comm hi]
  have hc (y : R3) : Δ (g ∘ φ) y = g (Δ φ y) := hφ.contDiffAt.laplacian_CLM_comp_left
  simp only [map_smul, map_neg, smul_eq_mul, one_div, inv_mul_eq_div]
  simpa only [hc, periodMean, Function.comp_apply] using he

theorem torus_fundamental_solution_complex {ψ : R3 → ℂ}
    (hL : 0 < L) (hp : cubePeriodic L ψ) (hψ : ContDiff ℝ 2 ψ) :
    IntegrableOn (fun y ↦ (torusGreen L y : ℂ) * (-(Δ ψ y))) (periodCell L) volume ∧
    (∫ y in periodCell L, (torusGreen L y : ℂ) * (-(Δ ψ y))) =
      ψ 0 - (1 / L ^ 3) • (∫ y in periodCell L, ψ y) := by
  simp only [← Complex.real_smul]
  exact ⟨integrable_torusGreen_smul hL (laplacian_continuous hψ).neg,
    torusGreen_smul_neg_laplacian hL hp hψ⟩

theorem sampledPotentialComplex_torus_limit {f : R3 → ℂ} (hL : 0 < L) (hf : Continuous f) :
    Tendsto (fun k ↦ sampledPotentialComplex k (periodMesh L k) f) atTop
      (𝓝 (∫ y in periodCell L, torusGreen L y • f y)) := by
  have hr := sampledPotential_torus_limit hL (f := fun x ↦ (f x).re) (Complex.continuous_re.comp hf)
  have hi := sampledPotential_torus_limit hL (f := fun x ↦ (f x).im) (Complex.continuous_im.comp hf)
  have hu := integrable_torusGreen_smul hL hf
  have hr' : (∫ y in periodCell L, torusGreen L y • f y).re =
      ∫ y in periodCell L, (torusGreen L y • f y).re := (integral_re hu).symm
  have hi' : (∫ y in periodCell L, torusGreen L y • f y).im =
      ∫ y in periodCell L, (torusGreen L y • f y).im := (integral_im hu).symm
  rw [← Complex.re_add_im (∫ y in periodCell L, torusGreen L y • f y), hr', hi']
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, sampledPotentialComplex_eq]
  exact ((Complex.continuous_ofReal.tendsto _).comp hr).add
    (((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I)

theorem sampledPotentialComplex_torus_poisson {ψ : R3 → ℂ}
    (hL : 0 < L) (hp : cubePeriodic L ψ) (hψ : ContDiff ℝ 2 ψ) :
    Tendsto (fun k ↦ sampledPotentialComplex k (periodMesh L k) (fun y ↦ -(Δ ψ y))) atTop
      (𝓝 (ψ 0 - (1 / L ^ 3) • (∫ y in periodCell L, ψ y))) := by
  rw [← torusGreen_smul_neg_laplacian hL hp hψ]
  exact sampledPotentialComplex_torus_limit hL (laplacian_continuous hψ).neg

end SeedCore.V5.B8Delta
