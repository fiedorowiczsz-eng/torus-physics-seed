import SeedCore.V5.Optics.B5RayDynamics
import SeedCore.V5.Optics.B5RayRadial
import Mathlib.Analysis.Calculus.MeanValue

/-!
First integrals on connected, open time intervals. The optical energy defect
is constant without assuming unit speed. Every component of the angular
momentum two-form is constant for a spherical medium, also across a smooth
centre. These results refer to the momentum equation itself.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : E → ℝ} {x v : ℝ → E} {t s : ℝ} {I : Set ℝ} {ρ : ℝ → ℝ}

/-- The invariant whose zero level is the unit-speed shell. -/
def speedDefect (n : E → ℝ) (x v : E) : ℝ := ‖n x • v‖ ^ 2 - n x ^ 2

theorem speedDefect_eq (n : E → ℝ) (x v : E) :
    speedDefect n x v = (n x) ^ 2 * (‖v‖ ^ 2 - 1) := by
  rw [speedDefect, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A component of the optical angular momentum with arbitrary linear
observables A and B. Choosing coordinate projections gives the usual minors. -/
def angular (A B : E →L[ℝ] ℝ) (n : E → ℝ) (x v : E) : ℝ :=
  n x * (A x * B v - B x * A v)

theorem angular_eq (A B : E →L[ℝ] ℝ) (n : E → ℝ) (x v : E) :
    angular A B n x v = A x * B (n x • v) - B x * A (n x • v) := by
  rw [angular, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem angular_ne_zero_position {A B : E →L[ℝ] ℝ} {q w : E}
    (h : angular A B n q w ≠ 0) : q ≠ 0 := by
  rintro rfl
  simp [angular] at h

variable [CompleteSpace E]

theorem IsRayOn.speedDefect_rate (h : IsRayOn n x v I)
    (ht : t ∈ I) (hn : DifferentiableAt ℝ n (x t)) :
    HasDerivAt (fun u => speedDefect n (x u) (v u)) 0 t := by
  obtain ⟨hx, hp⟩ := h t ht
  have hd := index_hasDerivAt hn hx
  refine (hp.norm_sq.sub (hd.pow 2)).congr_deriv ?_
  simp only [real_inner_smul_left, real_inner_comm (v t) (∇ n (x t)), Nat.cast_ofNat]
  ring

theorem IsRayOn.speedDefect_conserved (h : IsRayOn n x v I) (ho : IsOpen I)
    (hc : IsPreconnected I) (hn : ∀ t ∈ I, DifferentiableAt ℝ n (x t))
    (hs : s ∈ I) (ht : t ∈ I) :
    speedDefect n (x t) (v t) = speedDefect n (x s) (v s) := by
  have hd (u : ℝ) (hu : u ∈ I) := h.speedDefect_rate hu (hn u hu)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

theorem IsRayOn.unit_speed (h : IsRayOn n x v I) (ho : IsOpen I)
    (hc : IsPreconnected I) (hn : ∀ t ∈ I, DifferentiableAt ℝ n (x t))
    (hp : ∀ t ∈ I, 0 < n (x t)) (hs : s ∈ I) (hunit : ‖v s‖ = 1)
    (t : ℝ) (ht : t ∈ I) : ‖v t‖ = 1 := by
  have he := h.speedDefect_conserved ho hc hn hs ht
  rw [speedDefect_eq, speedDefect_eq, hunit, one_pow, sub_self, mul_zero] at he
  have hsq := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (hp t ht).ne')
  nlinarith [norm_nonneg (v t)]

/-- Unit-speed propagation gives the a priori growth bound independently
of the size or growth of derivatives of the index. -/
theorem IsRayOn.distance_le (h : IsRayOn n x v I) (hc : IsPreconnected I)
    (hunit : ∀ t ∈ I, ‖v t‖ = 1) (hs : s ∈ I) (ht : t ∈ I) :
    dist (x t) (x s) ≤ dist t s := by
  have hd (u : ℝ) (hu : u ∈ I) : DifferentiableAt ℝ x u := (h u hu).1.differentiableAt
  have hb (u : ℝ) (hu : u ∈ I) : ‖deriv x u‖ ≤ 1 := by rw [(h u hu).1.deriv, hunit u hu]
  have hm := (show Convex ℝ I from hc.ordConnected.convex).norm_image_sub_le_of_norm_deriv_le
    hd hb hs ht
  simpa only [dist_eq_norm, one_mul] using hm

theorem IsRayOn.angular_rate (h : IsRayOn (radial ρ) x v I) (A B : E →L[ℝ] ℝ)
    (ht : t ∈ I) (hn : DifferentiableAt ℝ (radial ρ) (x t)) :
    HasDerivAt (fun u => angular A B (radial ρ) (x u) (v u)) 0 t := by
  obtain ⟨hx, hp⟩ := h t ht
  rw [gradient_radial hn] at hp
  have h₁ := A.hasFDerivAt.comp_hasDerivAt t hx
  have h₂ := B.hasFDerivAt.comp_hasDerivAt t hx
  have h₃ := A.hasFDerivAt.comp_hasDerivAt t hp
  have h₄ := B.hasFDerivAt.comp_hasDerivAt t hp
  simp only [angular_eq]
  refine ((h₁.mul h₄).sub (h₂.mul h₃)).congr_deriv ?_
  simp only [Function.comp_apply, map_smul, smul_eq_mul]
  ring

/-- Bouguer's invariant without a restriction on the dimension. -/
theorem IsRayOn.angular_conserved (h : IsRayOn (radial ρ) x v I) (A B : E →L[ℝ] ℝ)
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : ∀ t ∈ I, DifferentiableAt ℝ (radial ρ) (x t)) (hs : s ∈ I) (ht : t ∈ I) :
    angular A B (radial ρ) (x t) (v t) = angular A B (radial ρ) (x s) (v s) := by
  have hd (u : ℝ) (hu : u ∈ I) := h.angular_rate A B hu (hn u hu)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

theorem IsRayOn.avoids_center (h : IsRayOn (radial ρ) x v I)
    {A B : E →L[ℝ] ℝ} (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : ∀ t ∈ I, DifferentiableAt ℝ (radial ρ) (x t)) (hs : s ∈ I)
    (hL : angular A B (radial ρ) (x s) (v s) ≠ 0) (t : ℝ) (ht : t ∈ I) :
    x t ≠ 0 :=
  angular_ne_zero_position ((h.angular_conserved A B ho hc hn hs ht).trans_ne hL)

end SeedCore.V5.B5Ray
