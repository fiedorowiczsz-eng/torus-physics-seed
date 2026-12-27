import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Eigenvalue equation and its differential

Use a complex eigenvalue variable even for Hermitian data. The fixed first argument
of the inner product makes the normalization equation complex-linear. Both the
equation and the analytic implicit function are therefore defined over ℂ.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology
open ContinuousLinearMap

namespace SeedCore.V5.B7Rel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- At a solution this map takes the value `(1, 0)`. -/
def eigenSystem (u : E) (p : (E →L[ℂ] E) × (ℂ × E)) : ℂ × E :=
  (⟪u, p.2.2⟫_ℂ, p.1 p.2.2 - p.2.1 • p.2.2)

theorem eigenSystem_eq (u : E) (A : E →L[ℂ] E) (z : ℂ) (v : E) :
    eigenSystem u (A, z, v) = (1, 0) ↔ ⟪u, v⟫_ℂ = 1 ∧ A v = z • v := by
  simp only [eigenSystem, Prod.mk.injEq, sub_eq_zero]

theorem contDiff_eigenSystem (u : E) : ContDiff ℂ ω (eigenSystem u) := by
  exact ((innerSL ℂ u).contDiff.comp contDiff_snd.snd).prodMk
    ((contDiff_fst.clm_apply contDiff_snd.snd).sub (contDiff_snd.fst.smul contDiff_snd.snd))

/-- The two terms in the derivative of each product occur in their natural order. -/
theorem fderiv_eigenSystem (u : E) (p q : (E →L[ℂ] E) × (ℂ × E)) :
    fderiv ℂ (eigenSystem u) p q =
      (⟪u, q.2.2⟫_ℂ, p.1 q.2.2 + q.1 p.2.2 - (p.2.1 • q.2.2 + q.2.1 • p.2.2)) := by
  have d₁ := hasFDerivAt_fst (𝕜 := ℂ) (p := p)
  have d₂ := hasFDerivAt_snd (𝕜 := ℂ) (p := p)
  have h := (((innerSL ℂ u).hasFDerivAt).comp p d₂.snd).prodMk
    ((d₁.clm_apply d₂.snd).sub (d₂.fst.smul d₂.snd))
  exact DFunLike.congr_fun h.fderiv q

/-- Derivative with respect to the pair (eigenvalue, vector), holding the operator fixed. -/
def jacobian (u : E) (p : (E →L[ℂ] E) × (ℂ × E)) : (ℂ × E) →L[ℂ] (ℂ × E) :=
  fderiv ℂ (eigenSystem u) p ∘L inr ℂ (E →L[ℂ] E) (ℂ × E)

theorem jacobian_apply (u : E) (A : E →L[ℂ] E) (z : ℂ) (v : E) (c : ℂ) (w : E) :
    jacobian u (A, z, v) (c, w) = (⟪u, w⟫_ℂ, A w - (z • w + c • v)) := by
  rw [jacobian, comp_apply, inr_apply, fderiv_eigenSystem]
  simp

theorem continuous_jacobian (u : E) : Continuous (jacobian u) :=
  ((contDiff_eigenSystem u).continuous_fderiv (by simp)).clm_comp continuous_const

end SeedCore.V5.B7Rel
