import SeedCore.V5.Optics.B5RayArcLength
import SeedCore.V5.Optics.B5RayEuler

/-!
Passage to arc length for a regular path. The reparametrized path has speed
one, the same optical time, and is stationary exactly when the original path
is stationary. The change of variables is constructed from the speed, not
chosen from solutions of the ray equation.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {γ : ℝ → E} {n : E → ℝ} {σ : ℝ ≃o ℝ}

def speed (γ : ℝ → E) (t : ℝ) : ℝ := ‖deriv γ t‖

theorem RegularSegment.speed_pos (h : RegularSegment n γ a b) (t : ℝ) (ht : t ∈ Icc a b) :
    0 < speed γ t := norm_pos_iff.mpr (h.regular t ht)

theorem RegularSegment.continuous_speed (h : RegularSegment n γ a b) :
    ContinuousOn (speed γ) (Icc a b) :=
  fun t ht => (h.velocity t ht).norm.continuousWithinAt

theorem RegularSegment.lengthCoordinate (h : RegularSegment n γ a b) :
    ∃ σ : ℝ ≃o ℝ, LengthCoordinate (speed γ) a b σ :=
  exists_lengthCoordinate h.lt.le h.continuous_speed h.speed_pos

theorem arc_velocity (h : RegularSegment n γ a b) (hσ : LengthCoordinate (speed γ) a b σ)
    (s : ℝ) (hs : s ∈ Icc (σ a) (σ b)) :
    HasDerivAt (γ ∘ σ.symm) ((speed γ (σ.symm s))⁻¹ • deriv γ (σ.symm s)) s :=
  (h.diff _ (inverse_mem_Icc hs)).hasDerivAt.scomp s (hσ.backward s hs)

theorem arc_unit_speed (h : RegularSegment n γ a b) (hσ : LengthCoordinate (speed γ) a b σ)
    (s : ℝ) (hs : s ∈ Icc (σ a) (σ b)) :
    ‖deriv (γ ∘ σ.symm) s‖ = 1 := by
  have hp := h.speed_pos _ (inverse_mem_Icc hs)
  rw [(arc_velocity h hσ s hs).deriv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact inv_mul_cancel₀ hp.ne'

theorem RegularSegment.reparam (h : RegularSegment n γ a b)
    (hσ : LengthCoordinate (speed γ) a b σ) :
    RegularSegment n (γ ∘ σ.symm) (σ a) (σ b) := by
  refine ⟨σ.strictMono h.lt, fun s hs => (arc_velocity h hσ s hs).differentiableAt,
    ?_, ?_, fun _ hs => h.index _ (inverse_mem_Icc hs), fun _ hs => h.positive _ (inverse_mem_Icc hs)⟩
  · intro s hs
    have hu := inverse_mem_Icc hs
    have hd := (contDiff_one_iff_deriv.mp hσ.inverseSmooth)
    have hc : ContinuousAt (fun r => deriv σ.symm r • deriv γ (σ.symm r)) s :=
      hd.2.continuousAt.smul ((h.velocity _ hu).comp σ.symm.continuous.continuousAt)
    refine hc.congr ?_
    have he : ∀ᶠ u in 𝓝 (σ.symm s), deriv γ u ≠ 0 :=
      (h.velocity _ hu).eventually (eventually_ne_nhds (h.regular _ hu))
    filter_upwards [σ.symm.continuous.continuousAt.eventually he] with r hr
    exact ((differentiableAt_of_deriv_ne_zero hr).hasDerivAt.scomp r
      (hd.1 r).hasDerivAt).deriv.symm
  · intro s hs
    exact norm_pos_iff.mp ((arc_unit_speed h hσ s hs).symm ▸ zero_lt_one)

/-- The change of variables preserves the original optical-time integral. -/
theorem opticalTime_arc (h : RegularSegment n γ a b)
    (hσ : LengthCoordinate (speed γ) a b σ) :
    opticalTime n (γ ∘ σ.symm) (σ a) (σ b) = opticalTime n γ a b := by
  let g : ℝ → ℝ := fun s => n (γ (σ.symm s))
  have hg : ContinuousOn g (σ '' uIcc a b) := by
    rintro s ⟨t, ht, rfl⟩
    rw [uIcc_of_le h.lt.le] at ht
    have hm : σ.symm (σ t) ∈ Icc a b := by rwa [σ.symm_apply_apply]
    exact ((h.index _ hm).continuousAt.comp (f := γ ∘ σ.symm) (x := σ t)
      ((h.diff _ hm).continuousAt.comp σ.symm.continuous.continuousAt)).continuousWithinAt
  have hf : ∀ x ∈ uIcc a b, HasDerivAt σ (speed γ x) x := by
    rw [uIcc_of_le h.lt.le]
    exact hσ.forward
  have hv : ContinuousOn (speed γ) (uIcc a b) := by
    rw [uIcc_of_le h.lt.le]
    exact h.continuous_speed
  calc
    opticalTime n (γ ∘ σ.symm) (σ a) (σ b) = ∫ s in σ a..σ b, g s := by
      apply integral_congr
      intro s hs
      rw [uIcc_of_le (σ.monotone h.lt.le)] at hs
      simp only [arc_unit_speed h hσ s hs, mul_one, Function.comp_apply, g]
    _ = ∫ t in a..b, (g ∘ σ) t * speed γ t := (integral_comp_mul_deriv' hf hv hg).symm
    _ = opticalTime n γ a b := by
      simp only [opticalTime, Function.comp_apply, g, σ.symm_apply_apply, speed]

theorem arc_momentum (h : RegularSegment n γ a b) (hσ : LengthCoordinate (speed γ) a b σ)
    (s : ℝ) (hs : s ∈ Icc (σ a) (σ b)) :
    n ((γ ∘ σ.symm) s) • deriv (γ ∘ σ.symm) s =
      (n (γ (σ.symm s)) / speed γ (σ.symm s)) • deriv γ (σ.symm s) := by
  rw [(arc_velocity h hσ s hs).deriv, smul_smul, div_eq_mul_inv]
  rfl

variable [CompleteSpace E]

/-- Pull back and push forward the Euler-Lagrange equation by the inverse
length map. In either direction the chain rule cancels the speed factor. -/
theorem stationary_iff_reparam (h : RegularSegment n γ a b)
    (hσ : LengthCoordinate (speed γ) a b σ) :
    Stationary n γ a b ↔ Stationary n (γ ∘ σ.symm) (σ a) (σ b) := by
  rw [stationary_iff_eulerLagrange h,
    stationary_iff_arc (h.reparam hσ) (arc_unit_speed h hσ)]
  constructor
  · intro hd s hs
    have ht := inverse_mem_Ioo hs
    have h₁ := (hd _ ht).scomp s (hσ.backward s (Ioo_subset_Icc_self hs))
    have h₂ := (h.speed_pos _ (Ioo_subset_Icc_self ht)).ne'
    refine (h₁.congr_deriv ?_).congr_of_eventuallyEq ?_
    · exact inv_smul_smul₀ h₂ _
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      exact arc_momentum h hσ u hu
  · intro hd t ht
    have hs : σ t ∈ Ioo (σ a) (σ b) := ⟨σ.strictMono ht.1, σ.strictMono ht.2⟩
    have h₁ := (hd _ hs).scomp t (hσ.forward t (Ioo_subset_Icc_self ht))
    refine (h₁.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply, σ.symm_apply_apply, speed]
    · filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      have hm : σ u ∈ Icc (σ a) (σ b) := ⟨σ.monotone hu.1, σ.monotone hu.2⟩
      simpa only [Function.comp_apply, σ.symm_apply_apply, speed] using
        (arc_momentum h hσ (σ u) hm).symm

/-- Fermat in an arbitrary regular parametrization implies the arc-length
ray equation after a constructed, increasing change of independent variable. -/
theorem fermat_reparametrize (h : RegularSegment n γ a b) (hs : Stationary n γ a b) :
    ∃ σ : ℝ ≃o ℝ, LengthCoordinate (speed γ) a b σ ∧ σ a = 0 ∧
      σ b = (∫ t in a..b, ‖deriv γ t‖) ∧
      opticalTime n (γ ∘ σ.symm) (σ a) (σ b) = opticalTime n γ a b ∧
      (∀ s ∈ Icc (σ a) (σ b), ‖deriv (γ ∘ σ.symm) s‖ = 1) ∧
      IsRayOn n (γ ∘ σ.symm) (deriv (γ ∘ σ.symm)) (Ioo (σ a) (σ b)) := by
  obtain ⟨σ, hσ⟩ := h.lengthCoordinate
  exact ⟨σ, hσ, (hσ.value _ (left_mem_Icc.mpr h.lt.le)).trans integral_same,
    hσ.value _ (right_mem_Icc.mpr h.lt.le), opticalTime_arc h hσ, arc_unit_speed h hσ,
    (stationary_iff_isRayOn (h.reparam hσ) (arc_unit_speed h hσ)).mp
      ((stationary_iff_reparam h hσ).mp hs)⟩

end SeedCore.V5.B5Ray
