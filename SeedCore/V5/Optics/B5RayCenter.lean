import SeedCore.V5.Optics.B5RayRadial

/-!
Regularity at the centre concerns the spatial function. The exact first
derivative criterion uses only the profile on nonnegative radii. A smooth
function of squared radius gives a useful sufficient condition at all orders.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → ℝ} {e : E} {k : ℕ∞ω}

/-- Spatial smoothness for profiles which are smooth functions of squared
radius. The auxiliary function need only be regular at nonnegative arguments. -/
theorem radial_sq_contDiff {g : ℝ → ℝ} (h : ∀ r : ℝ, 0 ≤ r → ρ r = g (r ^ 2))
    (hg : ∀ u : ℝ, 0 ≤ u → ContDiffAt ℝ k g u) : ContDiff ℝ k (radial ρ : E → ℝ) := by
  have he : (radial ρ : E → ℝ) = fun p => g (‖p‖ ^ 2) := funext fun p => h _ (norm_nonneg p)
  rw [he, contDiff_iff_contDiffAt]
  exact fun p => (hg _ (sq_nonneg ‖p‖)).comp p (contDiff_norm_sq ℝ).contDiffAt

/-- The right derivative of the profile suffices, even if its values on
negative arguments have no regularity. -/
theorem radial_zero_of_right_derivative
    (hd : HasDerivWithinAt ρ 0 (Ici 0) 0) :
    HasFDerivAt (radial ρ) (0 : E →L[ℝ] ℝ) (0 : E) := by
  have hc : Tendsto (fun p : E => ‖p‖) (𝓝 (0 : E)) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun p => norm_nonneg p)⟩
    simpa only [norm_zero] using (continuous_norm.tendsto (0 : E))
  apply hasFDerivAt_iff_tendsto.mpr
  simpa only [Function.comp_def, radial, norm_zero, sub_zero, smul_zero, norm_norm,
    zero_apply] using (hasDerivWithinAt_iff_tendsto.mp hd).comp hc

variable [CompleteSpace E]

/-- On any space with a unit direction, spatial differentiability at the
centre is equivalent to vanishing right derivative of the profile. -/
theorem differentiableAt_center_iff (he : ‖e‖ = 1) :
    DifferentiableAt ℝ (radial ρ) (0 : E) ↔ HasDerivWithinAt ρ 0 (Ici 0) 0 := by
  refine ⟨fun hn => ?_, fun hd => (radial_zero_of_right_derivative hd).differentiableAt⟩
  have hl : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hd := index_hasDerivAt (n := radial ρ)
    (show DifferentiableAt ℝ (radial ρ) ((0 : ℝ) • e) by rwa [zero_smul]) hl
  rw [zero_smul, gradient_radial_zero hn, inner_zero_left] at hd
  refine hd.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici
  intro t ht
  simp only [radial, norm_smul, Real.norm_of_nonneg (show 0 ≤ t from ht), he, mul_one]

/-- A nonzero radial slope at the origin precludes a spatial gradient. -/
theorem no_spatial_derivative_of_slope (he : ‖e‖ = 1) {d : ℝ}
    (hd : HasDerivAt ρ d 0) (hne : d ≠ 0) :
    ¬ DifferentiableAt ℝ (radial ρ) (0 : E) := by
  intro hn
  have hz := (differentiableAt_center_iff he).mp hn
  exact hne ((hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hz.derivWithin (uniqueDiffWithinAt_Ici _)))

end SeedCore.V5.B5Ray
