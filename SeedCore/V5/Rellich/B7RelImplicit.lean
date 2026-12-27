import SeedCore.V5.Rellich.B7RelJacobian

/-!
# Analytic implicit solution in the operator parameter

Varying the operator itself separates the complex implicit-function argument from
the subsequent restriction to a real curve of Hermitian operators.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter Module

namespace SeedCore.V5.B7Rel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : E →L[ℂ] E} {u r : E} {e : ℝ}

/-- The operator-dependent local chart. Only its centre needs to be Hermitian. -/
structure IsEigenchart (A : E →L[ℂ] E) (e : ℝ) (u r : E)
    (g : (E →L[ℂ] E) → ℂ × E) : Prop where
  center : g A = ((e : ℂ), u)
  analytic : AnalyticAt ℂ g A
  equation : ∀ᶠ B in 𝓝 A, eigenSystem r (B, g B) = (1, 0)
  isolated : ∀ᶠ p in 𝓝 (A, (e : ℂ)), ∀ w : E, w ≠ 0 → p.1 w = p.2 • w →
    p.2 = (g p.1).1 ∧ w = ⟪r, w⟫_ℂ • (g p.1).2

/-- The implicit function theorem at a simple eigenpair, with a fixed overlap. -/
theorem analytic_eigenchart [FiniteDimensional ℂ E]
    (hA : A.toLinearMap.IsSymmetric) (hu : ⟪r, u⟫_ℂ = 1) (he : A u = (e : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace A.toLinearMap (e : ℂ)) = 1) :
    ∃ g, IsEigenchart A e u r g := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hreg : ContDiffAt ℂ ω (eigenSystem r) (A, (e : ℂ), u) :=
    (contDiff_eigenSystem r).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := jacobian_invertible hA hu he hs
  let g := hreg.implicitFunction hn hi
  have hbase : g A = ((e : ℂ), u) := hreg.implicitFunction_apply_self hn hi
  have hg : AnalyticAt ℂ g A := (hreg.contDiffAt_implicitFunction hn hi).analyticAt
  have hzero := (eigenSystem_eq r A (e : ℂ) u).mpr ⟨hu, he⟩
  have heq : ∀ᶠ B in 𝓝 A, eigenSystem r (B, g B) = (1, 0) :=
    (hreg.eventually_apply_implicitFunction hn hi).mono fun _ hb => hb.trans hzero
  refine ⟨g, hbase, hg, heq, ?_⟩
  have hv : Tendsto (fun B => (g B).2) (𝓝 A) (𝓝 u) := by
    simpa only [hbase] using hg.continuousAt.snd.tendsto
  have hfst := continuous_fst.tendsto (A, (e : ℂ))
  have hsnd := continuous_snd.tendsto (A, (e : ℂ))
  have ht : Tendsto (fun p : (E →L[ℂ] E) × ℂ => (p.1, p.2, (g p.1).2))
      (𝓝 (A, (e : ℂ))) (𝓝 (A, (e : ℂ), u)) :=
    hfst.prodMk_nhds (hsnd.prodMk_nhds (hv.comp hfst))
  have hJ := ((continuous_jacobian r).tendsto _).comp ht
  filter_upwards [hJ.eventually hi.eventually_nhds, hfst.eventually heq] with p hj hp
  obtain ⟨h₁, h₂⟩ := (eigenSystem_eq r p.1 (g p.1).1 (g p.1).2).mp hp
  exact fun _ hw hm => rigidity_of_invertible hj h₁ h₂ hw hm

namespace IsEigenchart

variable {g : (E →L[ℂ] E) → ℂ × E}

/-- The actual Fréchet differential solves the linearized normalization and
eigenvalue equations in every direction `K`. -/
theorem differential (h : IsEigenchart A e u r g) (K : E →L[ℂ] E) :
    ⟪r, (fderiv ℂ g A K).2⟫_ℂ = 0 ∧
    A (fderiv ℂ g A K).2 + K u =
      (e : ℂ) • (fderiv ℂ g A K).2 + (fderiv ℂ g A K).1 • u := by
  have hf := ((contDiff_eigenSystem r).differentiable (by simp) (A, g A)).hasFDerivAt
  have hp := (hasFDerivAt_id (𝕜 := ℂ) A).prodMk h.analytic.differentiableAt.hasFDerivAt
  have heq : (fun _ => ((1 : ℂ), (0 : E))) =ᶠ[𝓝 A]
      eigenSystem r ∘ (fun B => (B, g B)) := h.equation.mono fun _ hB => hB.symm
  have hd := ((hf.comp A hp).congr_of_eventuallyEq heq).unique
    (hasFDerivAt_const ((1 : ℂ), (0 : E)) A)
  have hk := DFunLike.congr_fun hd K
  change fderiv ℂ (eigenSystem r) (A, g A) (K, fderiv ℂ g A K) = 0 at hk
  rw [fderiv_eigenSystem, h.center] at hk
  simpa only [Prod.mk_eq_zero, sub_eq_zero] using hk

/-- Operator form of Hellmann–Feynman. The perturbation direction may be complex. -/
theorem hellmann_feynman (h : IsEigenchart A e u r g)
    (hA : A.toLinearMap.IsSymmetric) (K : E →L[ℂ] E) :
    (fderiv ℂ g A K).1 * ⟪u, u⟫_ℂ = ⟪u, K u⟫_ℂ := by
  have he : A u = (e : ℂ) • u := by
    have h₀ := h.equation.self_of_nhds
    rw [h.center] at h₀
    exact ((eigenSystem_eq _ _ _ _).mp h₀).2
  have hi : ⟪u, A (fderiv ℂ g A K).2⟫_ℂ = (e : ℂ) * ⟪u, (fderiv ℂ g A K).2⟫_ℂ :=
    inner_eigen_apply hA he _
  have hx := congrArg (fun w : E => ⟪u, w⟫_ℂ) (h.differential K).2
  simp only [inner_add_right, inner_smul_right, hi] at hx
  exact (add_left_cancel hx).symm

end IsEigenchart
end SeedCore.V5.B7Rel
