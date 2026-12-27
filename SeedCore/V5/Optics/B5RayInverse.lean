import SeedCore.V5.Optics.B5RayInvariants

/-!
For a singular spherical index, nonzero angular momentum alone need not
yield a complete trajectory. In the inverse-radius medium the radial speed
is constant. A nonzero radial component is then incompatible with positive
radius for the entire time axis, even at nonzero angular momentum.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ρ : ℝ → ℝ} {x v : ℝ → E} {s t : ℝ} {I : Set ℝ} {A B : E →L[ℝ] ℝ}

/-- The torque still vanishes at x = 0 if the momentum equation itself is
satisfied there, irrespective of the value of its right hand side. -/
theorem IsRayOn.angular_rate_off_center (h : IsRayOn (radial ρ) x v I)
    (A B : E →L[ℝ] ℝ) (ht : t ∈ I) (hn : x t ≠ 0 → DifferentiableAt ℝ (radial ρ) (x t)) :
    HasDerivAt (fun u => angular A B (radial ρ) (x u) (v u)) 0 t := by
  by_cases hz : x t = 0
  · obtain ⟨hx, hp⟩ := h t ht
    have ha := A.hasFDerivAt.comp_hasDerivAt t hx
    have hb := B.hasFDerivAt.comp_hasDerivAt t hx
    have hc := A.hasFDerivAt.comp_hasDerivAt t hp
    have hd := B.hasFDerivAt.comp_hasDerivAt t hp
    simp only [angular_eq]
    refine ((ha.mul hd).sub (hb.mul hc)).congr_deriv ?_
    simp only [Function.comp_apply, hz, map_zero, map_smul, smul_eq_mul]
    ring
  · exact h.angular_rate A B ht (hn hz)

theorem IsRayOn.avoids_singular_center (h : IsRayOn (radial ρ) x v I)
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : ∀ q : E, q ≠ 0 → DifferentiableAt ℝ (radial ρ) q)
    (hs : s ∈ I) (hL : angular A B (radial ρ) (x s) (v s) ≠ 0) (t : ℝ) (ht : t ∈ I) :
    x t ≠ 0 := by
  have hd (u : ℝ) (hu : u ∈ I) := h.angular_rate_off_center A B hu (hn _)
  have he : angular A B (radial ρ) (x t) (v t) = angular A B (radial ρ) (x s) (v s) :=
    ho.is_const_of_deriv_eq_zero hc
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht hs
  exact angular_ne_zero_position (he.trans_ne hL)

/-- In an inverse-radius medium the derivative of the radius equals x · p,
which has zero derivative along a unit-speed trajectory. -/
theorem IsRayOn.inverse_radius_tangent (h : IsRayOn (radial ρ) x v univ)
    (hρ : ∀ r : ℝ, 0 < r → ρ r = r⁻¹) (he : ∀ t, x t ≠ 0) (hw : ‖v s‖ = 1) :
    ⟪x s, v s⟫ = 0 := by
  have hr (t : ℝ) := norm_pos_iff.mpr (he t)
  have hder (t : ℝ) : HasDerivAt ρ (-1 / ‖x t‖ ^ 2) ‖x t‖ := by
    refine ((hasDerivAt_id ‖x t‖).inv (hr t).ne').congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (hr t)] with r h'
    exact hρ r h'
  have hn (t : ℝ) : DifferentiableAt ℝ (radial ρ) (x t) :=
    (hder t).differentiableAt.comp _ ((contDiffAt_norm ℝ (n := 1) (he t)).differentiableAt one_ne_zero)
  have hp (t : ℝ) : 0 < radial ρ (x t) := by
    rw [radial, hρ _ (hr t)]
    exact inv_pos.mpr (hr t)
  have hu (t : ℝ) := h.unit_speed isOpen_univ isPreconnected_univ (fun u _ => hn u)
    (fun u _ => hp u) (mem_univ s) hw t (mem_univ _)
  let D := fun u => ⟪x u, radial ρ (x u) • v u⟫
  have hd (t : ℝ) : HasDerivAt D 0 t := by
    obtain ⟨hx, hP⟩ := h t (mem_univ _)
    rw [gradient_radial_of_hasDerivAt (he t) (hder t)] at hP
    refine (hx.inner ℝ hP).congr_deriv ?_
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hu t, one_pow,
      radial, hρ _ (hr t)]
    field_simp [(hr t).ne']
    ring
  have hc (t : ℝ) : D t = D s :=
    is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t s
  have hrad (t : ℝ) : HasDerivAt (fun u => ‖x u‖) (D s) t := by
    refine (norm_hasDerivAt (h t (mem_univ _)).1 (he t)).congr_deriv ?_
    rw [← hc t]
    simp only [D, real_inner_smul_right, radial, hρ _ (hr t), div_eq_mul_inv, mul_comm]
  have hzero (t : ℝ) : HasDerivAt (fun u => ‖x u‖ - (u - s) * D s) 0 t := by
    refine ((hrad t).sub (((hasDerivAt_id t).sub_const s).mul_const (D s))).congr_deriv ?_
    rw [one_mul, sub_self]
  by_contra hne
  have hD : D s ≠ 0 := by
    dsimp only [D]
    rw [real_inner_smul_right]
    exact mul_ne_zero (hp s).ne' hne
  let z := s - ‖x s‖ / D s
  have hz : (z - s) * D s = -‖x s‖ := by
    rw [show z - s = -(‖x s‖ / D s) by dsimp [z]; ring, neg_mul, div_mul_cancel₀ _ hD]
  have hline := is_const_of_deriv_eq_zero (f := fun u => ‖x u‖ - (u - s) * D s)
    (fun u => (hzero u).differentiableAt) (fun u => (hzero u).deriv) z s
  rw [hz, sub_self, zero_mul] at hline
  linarith [hr z]

/-- Oblique initial data. This obstruction also applies when the profile
is assigned an arbitrary finite value at zero. -/
theorem inverse_radius_oblique_no_global {q w : E} (hw : ‖w‖ = 1)
    (hρ : ∀ r : ℝ, 0 < r → ρ r = r⁻¹) (hL : angular A B (radial ρ) q w ≠ 0)
    (hd : ⟪q, w⟫ ≠ 0) (s : ℝ) :
    ¬ ∃ x v : ℝ → E, x s = q ∧ v s = w ∧ IsRayOn (radial ρ) x v univ := by
  rintro ⟨x, v, rfl, rfl, h⟩
  have hn (q : E) (hq : q ≠ 0) : DifferentiableAt ℝ (radial ρ) q := by
    have hc : ContDiffAt ℝ 1 (radial ρ) q := by
      apply radial_contDiffAt hq
      refine (contDiffAt_id.inv (norm_ne_zero_iff.mpr hq)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (norm_pos_iff.mpr hq)] with r h'
      exact hρ r h'
    exact hc.differentiableAt one_ne_zero
  have he := h.avoids_singular_center isOpen_univ isPreconnected_univ hn (mem_univ s) hL
  exact hd (h.inverse_radius_tangent hρ (fun u => he u (mem_univ _)) hw)

end SeedCore.V5.B5Ray
