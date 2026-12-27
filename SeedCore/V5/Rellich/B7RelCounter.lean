import SeedCore.V5.Rellich.B7RelSpectral
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# The missing unit-norm hypothesis

The one-level Hermitian family `[s]` has the analytic eigenvector `[2]` at
every parameter. The eigenvalue has slope 1, whereas the unnormalized
quadratic form is 4. No choice of a different local eigenbranch can repair
this mismatch while keeping the same initial vector.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix.Norms.Elementwise
open Filter Module

namespace SeedCore.V5.B7Rel.Counter

def family (s : ℝ) : Matrix Unit Unit ℂ := (s : ℂ) • (1 : Matrix Unit Unit ℂ)

def state : EuclideanSpace ℂ Unit := EuclideanSpace.single () (2 : ℂ)

theorem analytic (s : ℝ) : AnalyticAt ℝ family s := by
  have hc : ContDiff ℝ ω family := Complex.ofRealCLM.contDiff.smul contDiff_const
  exact hc.contDiffAt.analyticAt

theorem hermitian (s : ℝ) : (family s).IsHermitian :=
  Matrix.isHermitian_one.smul (show IsSelfAdjoint (s : ℂ) from Complex.conj_ofReal s)

theorem family_action (s : ℝ) (v : EuclideanSpace ℂ Unit) :
    (family s).toEuclideanLin v = (s : ℂ) • v := by
  rw [family, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply]

theorem simple : finrank ℂ (End.eigenspace (family 0).toEuclideanLin 0) = 1 := by
  have htop : End.eigenspace (family 0).toEuclideanLin 0 = ⊤ := by
    refine eq_top_iff.mpr fun w _ => End.mem_eigenspace_iff.mpr ?_
    rw [family_action, Complex.ofReal_zero]
  rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_unit]

theorem state_norm : ‖state‖ = 2 := by
  rw [state, PiLp.norm_single]
  norm_num

theorem state_ne_zero : state ≠ 0 := by
  intro h
  have hm := state_norm
  rw [h, norm_zero] at hm
  norm_num at hm

theorem state_inner : ⟪state, state⟫_ℂ = 4 := by
  rw [inner_self_eq_norm_sq_to_K, state_norm]
  norm_num

theorem family_deriv : HasDerivAt family 1 0 := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id' 0)
  exact (h.smul_const (1 : Matrix Unit Unit ℂ)).congr_deriv (one_smul ℂ _)

theorem expectation :
    ⟪state, (deriv family 0).toEuclideanLin state⟫_ℂ = 4 := by
  have hd : deriv family (0 : ℝ) = (1 : Matrix Unit Unit ℂ) := family_deriv.deriv
  rw [hd, Matrix.toLpLin_one, LinearMap.id_apply, state_inner]

/-- Every competing nonzero eigenbranch has the same slope. -/
theorem forced_slope {e : ℝ → ℝ} {v : ℝ → EuclideanSpace ℂ Unit}
    (hv : ∀ᶠ s in 𝓝 (0 : ℝ), v s ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), (family s).toEuclideanLin (v s) = (e s : ℂ) • v s) :
    deriv e 0 = 1 := by
  have h : e =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [hv, he] with s h₁ h₂
    rw [family_action] at h₂
    exact Complex.ofReal_injective (smul_left_injective ℂ h₁ h₂.symm)
  rw [h.deriv_eq, deriv_id]

/-- The unit-overlap equation cannot pass through this initial state. -/
theorem no_unit_overlap {v : ℝ → EuclideanSpace ℂ Unit} (hv : v 0 = state) :
    ¬ ∀ᶠ s in 𝓝 (0 : ℝ), ⟪state, v s⟫_ℂ = 1 := by
  intro h
  have h₀ := h.self_of_nhds
  rw [hv, state_inner] at h₀
  norm_num at h₀

/-- A concrete analytic simple eigenpair contradicting the formula without the denominator. -/
theorem unnormalized_counterexample :
    AnalyticAt ℝ family 0 ∧ (∀ s, (family s).IsHermitian) ∧
    finrank ℂ (End.eigenspace (family 0).toEuclideanLin 0) = 1 ∧ state ≠ 0 ∧
    (∀ s, (family s).toEuclideanLin state = (s : ℂ) • state) ∧
    ((deriv (id : ℝ → ℝ) (0 : ℝ) : ℝ) : ℂ) ≠ ⟪state, (deriv family 0).toEuclideanLin state⟫_ℂ ∧
    ((deriv (id : ℝ → ℝ) (0 : ℝ) : ℝ) : ℂ) =
      ⟪state, (deriv family 0).toEuclideanLin state⟫_ℂ / (‖state‖ : ℂ) ^ 2 := by
  refine ⟨analytic 0, hermitian, simple, state_ne_zero, fun s => family_action s state, ?_, ?_⟩
  · rw [deriv_id, expectation]
    norm_num
  · rw [deriv_id, expectation, state_norm]
    norm_num

end SeedCore.V5.B7Rel.Counter
