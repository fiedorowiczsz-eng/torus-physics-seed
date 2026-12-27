import SeedCore.V5.Green.B8DeltaClassical
import SeedCore.V5.Green.B8DeltaMass
import Mathlib.MeasureTheory.Group.Integral

/-!
The free-space fundamental solution as an identity of volume integrals.
Tests have two continuous real derivatives and compact support. The result
works for Banach-valued tests, in particular real and complex scalar tests.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory InnerProductSpace Laplacian Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : R3 → F}

theorem integrable_green_neg_laplacian (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ green x • (-(Δ φ x))) volume :=
  integrable_green_smul (laplacian_continuous hφ).neg (laplacian_compact hc).neg

theorem integral_greenReg_neg_laplacian {ε : ℝ} (hε : 0 < ε)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, greenReg ε x • (-(Δ φ x))) = ∫ x, source ε x • φ x := by
  simp_rw [smul_neg]
  rw [integral_neg, integral_smul_laplacian (greenReg_contDiff hε) hφ hc,
    ← neg_laplacian_greenReg hε]
  simp only [Pi.neg_apply, neg_smul, integral_neg]

theorem tendsto_greenReg_neg_laplacian [CompleteSpace F]
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, greenReg ε x • (-(Δ φ x))) (𝓝[>] 0) (𝓝 (φ 0)) := by
  refine (tendsto_integral_source_smul hφ.continuous hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_greenReg_neg_laplacian hε hφ hc).symm

/-- Distributional identity for the Newton kernel and compactly supported C² tests. -/
theorem integral_green_neg_laplacian [CompleteSpace F]
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, green x • (-(Δ φ x))) = φ 0 := by
  have ht := tendsto_integral_greenReg_smul
    (laplacian_continuous hφ).neg (laplacian_compact hc).neg
  exact tendsto_nhds_unique (ht.mono_left nhdsWithin_le_nhds)
    (tendsto_greenReg_neg_laplacian hφ hc)

/-- Translation invariance of the classical Laplacian. -/
theorem laplacian_translate (φ : R3 → F) (a x : R3) :
    Δ (fun y ↦ φ (y + a)) x = Δ φ (x + a) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]

theorem integrable_green_shift_smul (a : R3) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ green (x - a) • φ x) volume := by
  have h := integrable_green_smul (φ := fun y ↦ φ (y + a)) (by fun_prop)
    (hc.comp_homeomorph (Homeomorph.addRight a))
  simpa only [← sub_eq_add_neg, sub_add_cancel] using h.comp_add_right (-a)

theorem integrable_green_shift_neg_laplacian (a : R3)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ green (x - a) • (-(Δ φ x))) volume :=
  integrable_green_shift_smul a (laplacian_continuous hφ).neg (laplacian_compact hc).neg

/-- Evaluation at an arbitrary pole, with no restriction on the pole being
in or outside the support of the test. -/
theorem integral_green_shift_neg_laplacian [CompleteSpace F] (a : R3)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, green (x - a) • (-(Δ φ x))) = φ a := by
  have he := integral_green_neg_laplacian (φ := fun y ↦ φ (y + a)) (by fun_prop)
    (hc.comp_homeomorph (Homeomorph.addRight a))
  rw [← integral_add_right_eq_self (fun x ↦ green (x - a) • (-(Δ φ x))) a]
  simpa only [add_sub_cancel_right, zero_add, laplacian_translate] using he

/-- Full real-valued weak identity written with the explicit coefficient. -/
theorem coulomb_fundamental_solution {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x ↦ 1 / (4 * π * ‖x‖) * (-(Δ ψ x))) volume ∧
    (∫ x, 1 / (4 * π * ‖x‖) * (-(Δ ψ x))) = ψ 0 :=
  ⟨integrable_green_neg_laplacian hψ hc, integral_green_neg_laplacian hψ hc⟩

/-- Complex tests with real derivatives. This pairing is complex-linear. -/
theorem coulomb_fundamental_solution_complex {ψ : R3 → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x ↦ (green x : ℂ) * (-(Δ ψ x))) volume ∧
    (∫ x, (green x : ℂ) * (-(Δ ψ x))) = ψ 0 := by
  simp only [← Complex.real_smul]
  exact ⟨integrable_green_neg_laplacian hψ hc, integral_green_neg_laplacian hψ hc⟩

/-- Equivalent formulation as an integral against the Dirac measure. -/
theorem integral_green_eq_dirac [CompleteSpace F] (a : R3)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, green (x - a) • (-(Δ φ x))) = ∫ x, φ x ∂Measure.dirac a := by
  rw [integral_green_shift_neg_laplacian a hφ hc, integral_dirac]

end SeedCore.V5.B8Delta
