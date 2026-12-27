import SeedCore.V5.Optics.B5RayCalculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith

/-!
Differentiating a spherical refractive index. The derivative of the radial
profile away from the origin can also be recovered from differentiability
of the spatial function. At the centre a differentiable radial function
has zero gradient by evenness.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → ℝ} {x : E} {d : ℝ}

def radial (ρ : ℝ → ℝ) (x : E) : ℝ := ρ ‖x‖

theorem radial_contDiffAt {k : ℕ∞ω} (hx : x ≠ 0) (hρ : ContDiffAt ℝ k ρ ‖x‖) :
    ContDiffAt ℝ k (radial ρ) x :=
  hρ.comp x (contDiffAt_norm ℝ hx)

/-- Restrict the spatial function to the ray through the given point. -/
theorem profile_differentiableAt (hx : x ≠ 0) (hn : DifferentiableAt ℝ (radial ρ) x) :
    DifferentiableAt ℝ ρ ‖x‖ := by
  let L : ℝ → E := fun r => r • NormedSpace.normalize x
  have he : L ‖x‖ = x := NormedSpace.norm_smul_normalize x
  have hd : DifferentiableAt ℝ L ‖x‖ :=
    ((hasDerivAt_id ‖x‖).smul_const (NormedSpace.normalize x)).differentiableAt
  have hf : DifferentiableAt ℝ (radial ρ) (L ‖x‖) := by rwa [he]
  refine (hf.comp ‖x‖ hd).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (norm_pos_iff.mpr hx)] with r hr
  simp only [Function.comp_apply, radial, L, norm_smul, NormedSpace.norm_normalize hx,
    mul_one, Real.norm_of_nonneg hr.le]

variable [CompleteSpace E]

set_option maxHeartbeats 600000 in
/-- At positive radius the ordinary spherical gradient formula, with no
prescribed relationship between the profile and a putative spatial gradient. -/
theorem gradient_radial_of_hasDerivAt (hx : x ≠ 0) (hρ : HasDerivAt ρ d ‖x‖) :
    ∇ (radial ρ) x = (d / ‖x‖) • x := by
  have hn : DifferentiableAt ℝ (radial ρ) x :=
    hρ.differentiableAt.comp x ((contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero)
  apply ext_inner_right ℝ
  intro u
  let L : ℝ → E := fun t => x + t • u
  have hL : HasDerivAt L u 0 := by
    simpa only [L, id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
  have he : L 0 = x := by simp [L]
  have h₁ := index_hasDerivAt (n := radial ρ)
    (show DifferentiableAt ℝ (radial ρ) (L 0) by rwa [he]) hL
  have h₂ : HasDerivAt (fun t => radial ρ (L t)) (d * (⟪L 0, u⟫ / ‖L 0‖)) 0 :=
    (show HasDerivAt ρ d ‖L 0‖ by rwa [he]).comp 0
      (norm_hasDerivAt hL (by rwa [he]))
  have h : ⟪∇ (radial ρ) (L 0), u⟫ = d * (⟪L 0, u⟫ / ‖L 0‖) := h₁.unique h₂
  rw [he] at h
  rw [h, real_inner_smul_left]
  ring

/-- At a regular centre, differentiability of the spatial function forces
the gradient to vanish. -/
theorem gradient_radial_zero (hn : DifferentiableAt ℝ (radial ρ) (0 : E)) :
    ∇ (radial ρ) (0 : E) = 0 := by
  have hd (u : E) : HasDerivAt (fun t : ℝ => ρ ‖t • u‖)
      ⟪∇ (radial ρ) (0 : E), u⟫ 0 := by
    have hl : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u
    have h := index_hasDerivAt (n := radial ρ)
      (show DifferentiableAt ℝ (radial ρ) ((0 : ℝ) • u) by rwa [zero_smul]) hl
    simpa only [radial, zero_smul] using h
  apply ext_inner_right ℝ
  intro u
  have hneg : HasDerivAt (fun t : ℝ => ρ ‖t • u‖)
      (-⟪∇ (radial ρ) (0 : E), u⟫) 0 := by
    simpa only [smul_neg, norm_neg, inner_neg_right] using hd (-u)
  rw [inner_zero_left]
  linarith [(hd u).unique hneg]

/-- A single formula valid also at a regular centre, with Lean's division
convention at zero justified separately by evenness. -/
theorem gradient_radial (hn : DifferentiableAt ℝ (radial ρ) x) :
    ∇ (radial ρ) x = (deriv ρ ‖x‖ / ‖x‖) • x := by
  by_cases hx : x = 0
  · subst x
    rw [gradient_radial_zero hn, smul_zero]
  · exact gradient_radial_of_hasDerivAt hx (profile_differentiableAt hx hn).hasDerivAt

end SeedCore.V5.B5Ray
