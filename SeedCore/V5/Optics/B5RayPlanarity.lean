import SeedCore.V5.Optics.B5RaySingular
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Symmetry and planarity of spherical rays. An isometric embedding transports
the momentum law. Uniqueness under reflection makes the initial linear span
invariant, including in the degenerate radial case.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set
open scoped ContDiff Gradient

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {ρ : ℝ → ℝ} {x v : ℝ → E} {s : ℝ} {I : Set ℝ}

/-- Transfer between Euclidean spaces using a linear isometric embedding. -/
theorem IsRayOn.map_isometry (h : IsRayOn (radial ρ) x v I) (f : E →ₗᵢ[ℝ] F)
    (hn : ∀ t ∈ I, DifferentiableAt ℝ (radial ρ) (x t))
    (hf : ∀ t ∈ I, DifferentiableAt ℝ (radial ρ) (f (x t))) :
    IsRayOn (radial ρ) (f ∘ x) (f ∘ v) I := by
  intro t ht
  obtain ⟨hx, hp⟩ := h t ht
  refine ⟨f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx, ?_⟩
  have hd := f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp
  change HasDerivAt (fun u => f (radial ρ (x u) • v u)) (f (∇ (radial ρ) (x t))) t at hd
  rw [gradient_radial (hn t ht)] at hd
  simp only [Function.comp_apply]
  rw [gradient_radial (hf t ht)]
  simpa only [radial, f.norm_map, map_smul] using hd

/-- Invariance under all orthogonal coordinate changes. -/
theorem IsRayOn.orthogonal_image (h : IsRayOn (radial ρ) x v I) (f : E ≃ₗᵢ[ℝ] E)
    (hn : ∀ t ∈ I, DifferentiableAt ℝ (radial ρ) (x t)) :
    IsRayOn (radial ρ) (f ∘ x) (f ∘ v) I := by
  refine h.map_isometry f.toLinearIsometry hn ?_
  intro t ht
  have he : (radial ρ : E → ℝ) ∘ f.symm = radial ρ := by
    funext y
    simp only [Function.comp_apply, radial, f.symm.norm_map]
  have hd : DifferentiableAt ℝ (radial ρ) (f.symm (f (x t))) := by
    rw [f.symm_apply_apply]
    exact hn t ht
  have hd' := hd.comp (f (x t)) f.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt
  change DifferentiableAt ℝ ((radial ρ : E → ℝ) ∘ f.symm) (f (x t)) at hd'
  rw [he] at hd'
  exact hd'

/-- The ray is confined to every closed linear subspace containing its
initial position and velocity. -/
theorem IsRayOn.subspace_invariant (h : IsRayOn (radial ρ) x v I)
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : ∀ t ∈ I, ContDiffAt ℝ 2 (radial ρ) (x t)) (hp : ∀ t ∈ I, 0 < radial ρ (x t))
    (hs : s ∈ I) (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (hx : x s ∈ K) (hv : v s ∈ K) (t : ℝ) (ht : t ∈ I) :
    x t ∈ K ∧ v t ∈ K := by
  have h' := h.orthogonal_image K.reflection (fun u hu => (hn u hu).differentiableAt two_ne_zero)
  have he := h.unique_of_regular h' ho hc hn hp hs
    (Submodule.reflection_mem_subspace_eq_self hx).symm
    (Submodule.reflection_mem_subspace_eq_self hv).symm
  exact ⟨(Submodule.reflection_eq_self_iff _).mp (he.1 ht).symm,
    (Submodule.reflection_eq_self_iff _).mp (he.2 ht).symm⟩

/-- Planarity in arbitrary dimension, with both position and tangent in
the subspace spanned by the initial data. -/
theorem IsRayOn.planar (h : IsRayOn (radial ρ) x v I)
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : ∀ t ∈ I, ContDiffAt ℝ 2 (radial ρ) (x t)) (hp : ∀ t ∈ I, 0 < radial ρ (x t))
    (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
    x t ∈ Submodule.span ℝ ({x s, v s} : Set E) ∧ v t ∈ Submodule.span ℝ ({x s, v s} : Set E) := by
  let K := Submodule.span ℝ ({x s, v s} : Set E)
  let : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ ((finite_singleton (v s)).insert (x s))
  exact h.subspace_invariant ho hc hn hp hs K (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp)) t ht

end SeedCore.V5.B5Ray
