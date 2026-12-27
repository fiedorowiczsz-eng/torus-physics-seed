import SeedCore.V5.Rellich.B7RelNormalization
import SeedCore.V5.Rellich.B7RelEntries
import SeedCore.V5.Rellich.B7RelCounter
import SeedCore.V5.Rellich.B7RelAction
import SeedCore.V5.Rellich.B7RelAlong
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Checks on a coupled two-level system

The eigenvector varies with the real parameter and has a non-real second
component. Its norm varies even though the fixed complex overlap is one.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix.Norms.Elementwise
open Filter Module

namespace SeedCore.V5.B7Rel.Tests

def coupled (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s : ℂ) + (s : ℂ) ^ 2, Complex.I * (s : ℂ);
    -(Complex.I * (s : ℂ)), (s : ℂ) + 1]

def u : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

def explicitState (s : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  u + (Complex.I * (s : ℂ)) • EuclideanSpace.single 1 1

theorem norm_u : ‖u‖ = 1 := by
  rw [u, PiLp.norm_single, norm_one]

theorem coupled_hermitian (s : ℝ) : (coupled s).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [coupled]

theorem coupled_reg : ContDiffAt ℝ ω coupled 0 := by
  have hc : ContDiffAt ℝ ω (fun s : ℝ => (s : ℂ)) 0 := Complex.ofRealCLM.contDiff.contDiffAt
  apply matrix_contDiffAt_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact hc.add (hc.pow 2)
  · exact (contDiffAt_const (c := Complex.I)).mul hc
  · exact ((contDiffAt_const (c := Complex.I)).mul hc).neg
  · exact hc.add (contDiffAt_const (c := (1 : ℂ)))

theorem first (s : ℝ) (w : EuclideanSpace ℂ (Fin 2)) :
    ((coupled s).toEuclideanLin w) 0 =
      ((s : ℂ) + (s : ℂ) ^ 2) * w 0 + Complex.I * (s : ℂ) * w 1 := by
  rw [Matrix.toLpLin_apply]
  simp [coupled, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem second (s : ℝ) (w : EuclideanSpace ℂ (Fin 2)) :
    ((coupled s).toEuclideanLin w) 1 =
      -(Complex.I * (s : ℂ)) * w 0 + ((s : ℂ) + 1) * w 1 := by
  rw [Matrix.toLpLin_apply]
  simp [coupled, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem state_first (s : ℝ) : explicitState s 0 = 1 := by
  simp [explicitState, u]

theorem state_second (s : ℝ) : explicitState s 1 = Complex.I * (s : ℂ) := by
  simp [explicitState, u]

theorem state_zero : explicitState 0 = u := by simp [explicitState]

theorem explicit_gauge (s : ℝ) : ⟪u, explicitState s⟫_ℂ = 1 := by
  rw [u, EuclideanSpace.inner_single_left, state_first, map_one, one_mul]

theorem explicit_eigen (s : ℝ) :
    (coupled s).toEuclideanLin (explicitState s) = (s : ℂ) • explicitState s := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change ((coupled s).toEuclideanLin (explicitState s)) 0 = (s : ℂ) * explicitState s 0
    rw [first, state_first, state_second, ← sq (Complex.I * (s : ℂ)), mul_pow, Complex.I_sq]
    ring
  · change ((coupled s).toEuclideanLin (explicitState s)) 1 = (s : ℂ) * explicitState s 1
    rw [second, state_first, state_second]
    ring

theorem eigen_zero : (coupled 0).toEuclideanLin u = ((0 : ℝ) : ℂ) • u := by
  simpa only [state_zero] using explicit_eigen 0

theorem coupled_simple :
    finrank ℂ (End.eigenspace (coupled 0).toEuclideanLin ((0 : ℝ) : ℂ)) = 1 := by
  apply (simple_iff_spans (ne_zero_of_overlap (inner_unit norm_u)) eigen_zero).mpr
  intro w hw
  have h₁ := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) hw
  have hw₁ : w 1 = 0 := by simpa [second] using h₁
  refine ⟨w 0, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [u, hw₁]


theorem gauge_and_nonconstant_norm :
    ⟪u, explicitState 1⟫_ℂ = 1 ∧ ‖explicitState 1‖ ^ 2 = 2 := by
  refine ⟨explicit_gauge 1, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, state_first, state_second]
  norm_num

theorem state_tangent :
    HasDerivAt explicitState (Complex.I • EuclideanSpace.single 1 1) 0 := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id' 0)
  have hi : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I 0 :=
    (hc.const_mul Complex.I).congr_deriv (mul_one _)
  exact (hi.smul_const (EuclideanSpace.single (1 : Fin 2) 1)).const_add u

/-- Identify the analytic implicit solution using its uniqueness. This checks the
nontrivial complex tangent as well as the real eigenvalue derivative. -/
theorem analytic_identification :
    ∃ e v, IsBranch ω (fun s => (coupled s).toEuclideanLin) 0 0 u u e v ∧
      e =ᶠ[𝓝 0] id ∧ v =ᶠ[𝓝 0] explicitState ∧ HasDerivAt e 1 0 ∧
      HasDerivAt v (Complex.I • EuclideanSpace.single 1 1) 0 ∧
      ⟪u, (deriv coupled 0).toEuclideanLin u⟫_ℂ = 1 := by
  obtain ⟨e, v, hb, _, _, _, hh⟩ := rellich_matrix_analytic (e₀ := 0)
    coupled_reg.analyticAt (Eventually.of_forall coupled_hermitian) norm_u eigen_zero coupled_simple
  obtain ⟨he, hv⟩ := hb.unique (f := id) (w := explicitState) continuousAt_id rfl
    (Eventually.of_forall explicit_eigen) (Eventually.of_forall explicit_gauge)
  have hd : HasDerivAt e 1 0 := (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq he.symm
  refine ⟨e, v, hb, he.symm, hv.symm, hd, state_tangent.congr_of_eventuallyEq hv.symm, ?_⟩
  rw [← hh, hd.deriv, Complex.ofReal_one]

/-- The algebraic multiplicity formulation yields a unique normalized complex
pair on a common spectral window, even when the candidate vector is unrestricted. -/
theorem local_unique_pair :
    ∃ ε > 0, ∃ δ > 0, ∀ s ∈ Metric.ball (0 : ℝ) ε,
      ∃! q : ℂ × EuclideanSpace ℂ (Fin 2), dist q.1 0 < δ ∧
      (coupled s).toEuclideanLin q.2 = q.1 • q.2 ∧ ⟪u, q.2⟫_ℂ = 1 := by
  have hm := (matrix_multiplicity_eq (coupled_hermitian 0) _).trans coupled_simple
  have hc : ContDiffAt ℝ 1 coupled 0 := coupled_reg.analyticAt.contDiffAt
  obtain ⟨_, _, _, _, ⟨ε, hε, δ, hδ, _, _, h⟩, _⟩ := rellich_at_zero (e₀ := 0)
    (matrix_contDiffAt_iff.mp hc) (Eventually.of_forall coupled_hermitian) norm_u eigen_zero hm
  refine ⟨ε, hε, δ, hδ, fun s hs => ?_⟩
  simpa only [Complex.ofReal_zero] using (h s hs).2.2.2.2

/-- The general nonunit result gives the actual slope 1 on the one-level example,
and exposes the two possible choices of fixed overlap. -/
theorem corrected_slope :
    ∃ e v, IsBranch 1 (fun s => (Counter.family s).toEuclideanLin) 0 0
      Counter.state (reference Counter.state) e v ∧
      HasDerivAt e 1 0 ∧ (∀ᶠ s in 𝓝 0, ⟪Counter.state, v s⟫_ℂ = 4) ∧
      (∀ᶠ s in 𝓝 0, ⟪Counter.state,
        ((‖Counter.state‖ : ℂ) ^ 2)⁻¹ • v s⟫_ℂ = 1) := by
  have hs : finrank ℂ (End.eigenspace (Counter.family 0).toEuclideanLin
      ((0 : ℝ) : ℂ)) = 1 := by simpa only [Complex.ofReal_zero] using Counter.simple
  obtain ⟨e, v, hb, hscale, hd, _⟩ := rellich_matrix_nonunit (n := 1) (e₀ := 0)
    one_ne_zero (Counter.analytic 0).contDiffAt (Eventually.of_forall Counter.hermitian)
    Counter.state_ne_zero (Counter.family_action 0 _) hs
  refine ⟨e, v, hb, ?_, ?_, hb.with_unit_overlap.overlap⟩
  · apply hd.congr_deriv
    rw [Counter.expectation, Counter.state_norm]
    norm_num
  · filter_upwards [hscale] with s h
    rw [h, Counter.state_norm]
    norm_num


/-- The factor 4 cannot be made into the eigenvalue slope by another choice of branch. -/
theorem no_uncorrected_branch :
    ¬ ∃ (e : ℝ → ℝ) (v : ℝ → EuclideanSpace ℂ Unit),
      ContinuousAt v 0 ∧ v 0 = Counter.state ∧
      (∀ᶠ s in 𝓝 0, (Counter.family s).toEuclideanLin (v s) = (e s : ℂ) • v s) ∧
      ((deriv e 0 : ℝ) : ℂ) =
        ⟪Counter.state, (deriv Counter.family 0).toEuclideanLin Counter.state⟫_ℂ := by
  rintro ⟨e, v, hv, h₀, he, h⟩
  have hn : v 0 ≠ 0 := by rw [h₀]; exact Counter.state_ne_zero
  have hs := Counter.forced_slope (hv.eventually_ne hn) he
  rw [hs, Counter.expectation] at h
  norm_num at h

/-- A genuinely C¹ test. Its derivative is the absolute value. -/
def bend (s : ℝ) : ℝ := s * |s| / 2

theorem bend_deriv (s : ℝ) : HasDerivAt bend |s| s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · apply (((hasDerivAt_id' s).mul (hasDerivAt_abs_neg hs)).div_const 2).congr_deriv
    rw [abs_of_neg hs]
    ring
  · rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hc : ContinuousAt (fun t : ℝ => |t| / 2) 0 :=
      continuous_abs.continuousAt.div_const 2
    have ht : Tendsto (fun t : ℝ => |t| / 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero, zero_div] using (hc.continuousWithinAt (s := {0}ᶜ)).tendsto
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have ht' : t ≠ 0 := ht0
    simp only [bend, zero_add, abs_zero, zero_mul, zero_div, sub_zero, smul_eq_mul]
    rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ ht', one_mul]
  · apply (((hasDerivAt_id' s).mul (hasDerivAt_abs_pos hs)).div_const 2).congr_deriv
    rw [abs_of_pos hs]
    ring

theorem bend_reg : ContDiff ℝ 1 bend := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (bend_deriv s).differentiableAt, ?_⟩
  have hd : deriv bend = abs := funext fun s => (bend_deriv s).deriv
  rw [hd]
  exact continuous_abs

theorem bend_nonanalytic : ¬ AnalyticAt ℝ bend 0 := by
  intro ha
  have hd : deriv bend = abs := funext fun s => (bend_deriv s).deriv
  have h := ha.deriv.differentiableAt
  rw [hd] at h
  exact not_differentiableAt_abs_zero h

/-- A simple level whose eigenvalue is C¹ and cannot be analytic. -/
theorem c1_only :
    ∃ e v, IsBranch 1 (fun s => (Counter.family (bend s)).toEuclideanLin) 0 0
      (EuclideanSpace.single () 1) (EuclideanSpace.single () 1) e v ∧
      HasDerivAt e 0 0 ∧ ¬ AnalyticAt ℝ e 0 := by
  let w : EuclideanSpace ℂ Unit := EuclideanSpace.single () 1
  have hw : ‖w‖ = 1 := by
    change ‖EuclideanSpace.single () (1 : ℂ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have h₀ : bend 0 = 0 := by simp [bend]
  have hr : ContDiffAt ℝ 1 (fun s => Counter.family (bend s)) 0 :=
    (Counter.analytic (bend 0)).contDiffAt.comp 0 bend_reg.contDiffAt
  have he : (Counter.family (bend 0)).toEuclideanLin w = ((0 : ℝ) : ℂ) • w := by
    rw [Counter.family_action, h₀]
  have hs : finrank ℂ (End.eigenspace (Counter.family (bend 0)).toEuclideanLin
      ((0 : ℝ) : ℂ)) = 1 := by
    rw [h₀, Complex.ofReal_zero]
    exact Counter.simple
  obtain ⟨e, v, hb, _⟩ := rellich_matrix_C1 (e₀ := 0) hr
    (Eventually.of_forall fun s => Counter.hermitian (bend s)) hw he hs
  have heq := (hb.unique (f := bend) (w := fun _ => w) bend_reg.continuous.continuousAt
    h₀ (Eventually.of_forall fun s => Counter.family_action (bend s) w)
    (Eventually.of_forall fun _ => inner_unit hw)).1
  refine ⟨e, v, hb, ?_, fun h => bend_nonanalytic (h.congr heq.symm)⟩
  exact ((bend_deriv 0).congr_deriv abs_zero).congr_of_eventuallyEq heq.symm


theorem state_norm_sq (s : ℝ) : ‖explicitState s‖ ^ 2 = 1 + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, state_first, state_second, norm_one,
    one_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- On this moving eigenvector the raw quadratic form is not constant even
though the eigenvalue slope remains one. -/
theorem along_quadratic_form :
    ∀ᶠ s in 𝓝 (0 : ℝ), ⟪explicitState s,
      (deriv coupled s).toEuclideanLin (explicitState s)⟫_ℂ = 1 + (s : ℂ) ^ 2 := by
  obtain ⟨e, v, hb, he, hv, _⟩ := analytic_identification
  have hh := hb.matrix_hf_near (by simp) coupled_reg (Eventually.of_forall coupled_hermitian)
  filter_upwards [hh, he.eventuallyEq_nhds, hv, hb.nonzero] with s hd h₁ h₂ hne
  have hn := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))
  have hm := (eq_div_iff hn).mp hd.2
  rw [h₁.deriv_eq, deriv_id, Complex.ofReal_one, one_mul, h₂] at hm
  rw [← hm, ← Complex.ofReal_pow, state_norm_sq, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_one]

/-- Test the action-only interface on the complex line. -/
theorem scalar_action :
    ∃ e v, IsBranch 1 (fun s : ℝ => (s : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      0 0 1 1 e v ∧ HasDerivAt e 1 0 := by
  let H : ℝ → ℂ →ₗ[ℂ] ℂ := fun s => (s : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  have hc : ∀ w : ℂ, ContDiffAt ℝ 1 (fun s => H s w) 0 :=
    fun w => Complex.ofRealCLM.contDiff.contDiffAt.smul (contDiffAt_const (c := w))
  have hs : ∀ s, (H s).IsSymmetric := by
    intro s x y
    change ⟪(s : ℂ) • x, y⟫_ℂ = ⟪x, (s : ℂ) • y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have h₀ : H 0 1 = ((0 : ℝ) : ℂ) • (1 : ℂ) := rfl
  obtain ⟨e, v, hb, hd, _⟩ := rellich_action_C1 (e₀ := 0) hc (Eventually.of_forall hs)
    (norm_one : ‖(1 : ℂ)‖ = 1) h₀ (fun w _ => ⟨w, mul_one _⟩)
  have h₁ : HasDerivAt (fun s => H s 1) 1 0 := by
    change HasDerivAt (fun s : ℝ => (s : ℂ) * 1) 1 0
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id' 0)
  refine ⟨e, v, hb, hd.congr_deriv ?_⟩
  rw [h₁.deriv, inner_unit norm_one, Complex.one_re]

end SeedCore.V5.B7Rel.Tests
