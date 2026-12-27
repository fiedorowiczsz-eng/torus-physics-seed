import SeedCore.V5.Optics.B5RayCenter
import SeedCore.V5.Optics.B5RayHessian
import SeedCore.V5.Optics.B5RayFermat

/-!
Sharp centre criterion for a C² spherical profile. On a nontrivial Euclidean
space, the spatial index is C² exactly when the radial derivative at zero
vanishes. In particular the global variational Cauchy theorem can be stated
using hypotheses on the scalar profile alone.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set
open scoped ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → ℝ} {e w : E}

section Smooth

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem differentiable_radial (hρ : ∀ r : ℝ, 0 ≤ r → ContDiffAt ℝ 2 ρ r)
    (h₀ : deriv ρ 0 = 0) : Differentiable ℝ (radial ρ : E → ℝ) := by
  intro p
  by_cases hp : p = 0
  · subst p
    have hd := ((hρ 0 le_rfl).differentiableAt two_ne_zero).hasDerivAt.congr_deriv h₀
    exact (radial_zero_of_right_derivative hd.hasDerivWithinAt).differentiableAt
  · exact (radial_contDiffAt hp (hρ _ (norm_nonneg _))).differentiableAt two_ne_zero

theorem gradient_radial_dslope (hρ : ∀ r : ℝ, 0 ≤ r → ContDiffAt ℝ 2 ρ r)
    (h₀ : deriv ρ 0 = 0) :
    ∇ (radial ρ : E → ℝ) = radialField (dslope (deriv ρ) 0) := by
  funext x
  rw [gradient_radial (differentiable_radial hρ h₀ x), radialField]
  by_cases hx : x = 0
  · simp [hx]
  · rw [dslope_of_ne _ (norm_ne_zero_iff.mpr hx), slope_def_field, h₀, sub_zero, sub_zero]

/-- At the centre the derivative of the gradient is ρ″(0) times the identity. -/
theorem hessian_at_center (hρ : ∀ r : ℝ, 0 ≤ r → ContDiffAt ℝ 2 ρ r)
    (h₀ : deriv ρ 0 = 0) :
    HasFDerivAt (∇ (radial ρ)) (deriv (deriv ρ) 0 • ContinuousLinearMap.id ℝ E) (0 : E) := by
  have hd : ContDiffAt ℝ 1 (deriv ρ) 0 := (hρ 0 le_rfl).derivWithin le_rfl
  rw [gradient_radial_dslope hρ h₀]
  simpa only [dslope_same] using (radialField_derivative_zero (E := E)
    (continuousAt_dslope_same.mpr (hd.differentiableAt one_ne_zero)))

theorem gradient_radial_contDiff (hρ : ∀ r : ℝ, 0 ≤ r → ContDiffAt ℝ 2 ρ r)
    (h₀ : deriv ρ 0 = 0) :
    ContDiff ℝ 1 (∇ (radial ρ : E → ℝ)) := by
  have hd (x : E) (hx : x ≠ 0) : ContDiffAt ℝ 1 (∇ (radial ρ)) x :=
    gradient_contDiffAt (radial_contDiffAt hx (hρ _ (norm_nonneg _)))
  rw [contDiff_one_iff_fderiv]
  constructor
  · intro x
    by_cases hx : x = 0
    · subst x
      exact (hessian_at_center hρ h₀).differentiableAt
    · exact (hd x hx).differentiableAt one_ne_zero
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      rw [gradient_radial_dslope hρ h₀]
      exact radialField_continuousAt_fderiv_zero
        (fun r hr => (hρ r hr).derivWithin le_rfl) h₀
    · exact (hd x hx).continuousAt_fderiv one_ne_zero

theorem radial_contDiff_two (hρ : ∀ r : ℝ, 0 ≤ r → ContDiffAt ℝ 2 ρ r)
    (h₀ : deriv ρ 0 = 0) : ContDiff ℝ 2 (radial ρ : E → ℝ) := by
  change ContDiff ℝ (1 + 1) (radial ρ : E → ℝ)
  refine contDiff_succ_iff_fderiv.mpr ⟨differentiable_radial hρ h₀, by simp, ?_⟩
  rw [← toDual_comp_gradient]
  exact (InnerProductSpace.toDual ℝ E).contDiff.comp (gradient_radial_contDiff hρ h₀)

theorem radial_contDiff_two_iff (he : ‖e‖ = 1)
    (hρ : ∀ r : ℝ, 0 ≤ r → ContDiffAt ℝ 2 ρ r) :
    ContDiff ℝ 2 (radial ρ : E → ℝ) ↔ deriv ρ 0 = 0 := by
  refine ⟨fun h => ?_, radial_contDiff_two hρ⟩
  by_contra h₀
  exact no_spatial_derivative_of_slope he
    ((hρ 0 le_rfl).differentiableAt two_ne_zero).hasDerivAt h₀ (h.differentiable two_ne_zero _)

end Smooth

/-- Global existence and uniqueness from one-dimensional data, including
an initial position at the centre or a path passing through it. -/
theorem existsUnique_global_profile [FiniteDimensional ℝ E]
    (hρ : ∀ r : ℝ, 0 ≤ r → ContDiffAt ℝ 2 ρ r)
    (hp : ∀ r : ℝ, 0 ≤ r → 0 < ρ r) (h₀ : deriv ρ 0 = 0)
    (q : E) (hw : ‖w‖ = 1) (s : ℝ) :
    ∃! X : ℝ → E, X s = q ∧ deriv X s = w ∧ FermatArc (radial ρ) X :=
  existsUnique_global_fermat (radial_contDiff_two hρ h₀) (fun _ => hp _ (norm_nonneg _)) q hw s

end SeedCore.V5.B5Ray
