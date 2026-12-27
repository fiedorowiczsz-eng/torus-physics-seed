import SeedCore.V5.Optics.B5RayBouguer

/-!
For a complete unit-speed ray in a spherical medium the squared angular
momentum vanishes exactly when the ray passes through the centre. This is
a fact about the equation, not an additional condition on its solutions.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → ℝ} {x v : ℝ → E} {s : ℝ} {q w : E}

/-- Squared impact distance at the given tangent, times the squared index. -/
theorem bouguerSq_normal (ρ : ℝ → ℝ) (q : E) (hw : ‖w‖ = 1) :
    bouguerSq ρ q w = (ρ ‖q‖) ^ 2 * ‖q - ⟪q, w⟫ • w‖ ^ 2 := by
  rw [bouguerSq_factor, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]
  ring

theorem collinear_of_bouguerSq_zero (hp : 0 < radial ρ q) (hw : ‖w‖ = 1)
    (hL : bouguerSq ρ q w = 0) : q = ⟪q, w⟫ • w := by
  rw [bouguerSq_normal ρ q hw] at hL
  have he := (mul_eq_zero.mp hL).resolve_left (pow_ne_zero 2 hp.ne')
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

variable [CompleteSpace E]

theorem acceleration_zero_of_bouguerSq_zero (hn : DifferentiableAt ℝ (radial ρ) q)
    (hp : 0 < radial ρ q) (hw : ‖w‖ = 1) (hL : bouguerSq ρ q w = 0) :
    acceleration (radial ρ) q w = 0 := by
  have hq := collinear_of_bouguerSq_zero hp hw hL
  have hg : ∃ c : ℝ, ∇ (radial ρ) q = c • w := by
    refine ⟨deriv ρ ‖q‖ / ‖q‖ * ⟪q, w⟫, ?_⟩
    rw [gradient_radial hn, ← smul_smul]
    exact congrArg (fun z => (deriv ρ ‖q‖ / ‖q‖) • z) hq
  obtain ⟨c, hc⟩ := hg
  rw [acceleration, hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hw, one_pow,
    mul_one, sub_self, smul_zero]

/-- Every global radial ray with zero angular momentum is a straight line
with the prescribed velocity, including at a regular centre. -/
theorem IsRayOn.central_line (h : IsRayOn (radial ρ) x v univ)
    (hn : ∀ t, DifferentiableAt ℝ (radial ρ) (x t)) (hp : ∀ t, 0 < radial ρ (x t))
    (hw : ‖v s‖ = 1) (hL : bouguerSq ρ (x s) (v s) = 0) :
    (∀ t, v t = v s) ∧ (∀ t, x t = x s + (t - s) • v s) := by
  have hd (t : ℝ) : HasDerivAt v 0 t := by
    have hu := h.unit_speed isOpen_univ isPreconnected_univ (fun u _ => hn u)
      (fun u _ => hp u) (mem_univ s) hw t (mem_univ t)
    have he := h.bouguerSq_conserved isOpen_univ isPreconnected_univ (fun u _ => hn u)
      (mem_univ s) (mem_univ t)
    exact (h.velocity (fun u _ => hn u) (fun u _ => hp u) t (mem_univ _)).congr_deriv
      (acceleration_zero_of_bouguerSq_zero (hn t) (hp t) hu (he.trans hL))
  have hv (t : ℝ) : v t = v s :=
    is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s
  have hx (t : ℝ) : HasDerivAt (fun u => x u - (u - s) • v s) 0 t := by
    refine ((h t (mem_univ _)).1.sub (((hasDerivAt_id t).sub_const s).smul_const (v s))).congr_deriv ?_
    rw [one_smul, hv t, sub_self]
  refine ⟨hv, fun t => sub_eq_iff_eq_add.mp ?_⟩
  have he := is_const_of_deriv_eq_zero (f := fun u => x u - (u - s) • v s)
    (fun u => (hx u).differentiableAt) (fun u => (hx u).deriv) t s
  simpa only [sub_self, zero_smul, sub_zero] using he

/-- Sharp criterion for omitting the centre from the domain of a global ray. -/
theorem IsRayOn.avoids_iff_bouguerSq_pos (h : IsRayOn (radial ρ) x v univ)
    (hn : ∀ t, DifferentiableAt ℝ (radial ρ) (x t)) (hp : ∀ t, 0 < radial ρ (x t))
    (hw : ‖v s‖ = 1) :
    (∀ t, x t ≠ 0) ↔ 0 < bouguerSq ρ (x s) (v s) := by
  constructor
  · intro hne
    have hnn : 0 ≤ bouguerSq ρ (x s) (v s) := by
      rw [bouguerSq_normal ρ (x s) hw]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine lt_of_le_of_ne hnn (fun hzero => ?_)
    have hline := (h.central_line hn hp hw hzero.symm).2
    have hq := collinear_of_bouguerSq_zero (hp s) hw hzero.symm
    apply hne (s - ⟪x s, v s⟫)
    rw [hline, show s - ⟪x s, v s⟫ - s = -⟪x s, v s⟫ by ring,
      neg_smul, ← sub_eq_add_neg, sub_eq_zero]
    exact hq
  · intro hpos t ht
    have he := h.bouguerSq_conserved isOpen_univ isPreconnected_univ (fun u _ => hn u)
      (mem_univ s) (mem_univ t)
    rw [← he, ht] at hpos
    simp [bouguerSq] at hpos

end SeedCore.V5.B5Ray
