import SeedCore.V5.Optics.B5RayInvariants
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The squared length of the angular-momentum bivector. Unlike a selected
component this controls access to a sphere independently of a choice of plane.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → ℝ} {x v : ℝ → E} {s t : ℝ} {I : Set ℝ}

/-- Squared area of the parallelogram spanned by position and optical momentum. -/
def bouguerSq (ρ : ℝ → ℝ) (x v : E) : ℝ :=
  ‖x‖ ^ 2 * ‖radial ρ x • v‖ ^ 2 - ⟪x, radial ρ x • v⟫ ^ 2

theorem bouguerSq_factor (ρ : ℝ → ℝ) (x v : E) :
    bouguerSq ρ x v = (ρ ‖x‖) ^ 2 * (‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫ ^ 2) := by
  rw [bouguerSq, radial, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem bouguerSq_le (ρ : ℝ → ℝ) (x v : E) (hv : ‖v‖ = 1) :
    bouguerSq ρ x v ≤ (ρ ‖x‖ * ‖x‖) ^ 2 := by
  rw [bouguerSq_factor, hv, one_pow, mul_one, mul_pow]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)

/-- The signed SEED component and the dimension-independent squared invariant
agree after squaring in the plane. -/
theorem bouguerSq_plane (ρ : ℝ → ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    bouguerSq ρ x v =
      (angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1) (radial ρ) x v) ^ 2 := by
  have he : ⟪x, v⟫ = v 0 * x 0 + v 1 * x 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [bouguerSq_factor, he, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  change ρ ‖x‖ ^ 2 * _ = (ρ ‖x‖ * (x 0 * v 1 - x 1 * v 0)) ^ 2
  ring

variable [CompleteSpace E]

theorem IsRayOn.bouguerSq_rate (h : IsRayOn (radial ρ) x v I)
    (ht : t ∈ I) (hn : DifferentiableAt ℝ (radial ρ) (x t)) :
    HasDerivAt (fun u => bouguerSq ρ (x u) (v u)) 0 t := by
  obtain ⟨hx, hp⟩ := h t ht
  rw [gradient_radial hn] at hp
  refine ((hx.norm_sq.mul hp.norm_sq).sub ((hx.inner ℝ hp).pow 2)).congr_deriv ?_
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm (x t) (v t),
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Nat.cast_ofNat]
  ring

theorem IsRayOn.bouguerSq_conserved (h : IsRayOn (radial ρ) x v I)
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : ∀ t ∈ I, DifferentiableAt ℝ (radial ρ) (x t)) (hs : s ∈ I) (ht : t ∈ I) :
    bouguerSq ρ (x t) (v t) = bouguerSq ρ (x s) (v s) := by
  have hd (u : ℝ) (hu : u ∈ I) := h.bouguerSq_rate hu (hn u hu)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

/-- Exact first-order radial identity in arc length, with no division by a
turning-point velocity. -/
theorem IsRayOn.radius_identity (h : IsRayOn (radial ρ) x v I)
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hn : ∀ t ∈ I, DifferentiableAt ℝ (radial ρ) (x t))
    (hp : ∀ t ∈ I, 0 < radial ρ (x t)) (hs : s ∈ I) (hw : ‖v s‖ = 1)
    (ht : t ∈ I) (hne : x t ≠ 0) :
    (deriv (fun u => ‖x u‖) t) ^ 2 =
      1 - bouguerSq ρ (x s) (v s) / (ρ ‖x t‖ * ‖x t‖) ^ 2 := by
  have hv := h.unit_speed ho hc hn hp hs hw t ht
  have h₁ : ρ ‖x t‖ ≠ 0 := (hp t ht).ne'
  have h₂ := norm_ne_zero_iff.mpr hne
  rw [(norm_hasDerivAt (h t ht).1 hne).deriv,
    ← h.bouguerSq_conserved ho hc hn hs ht, bouguerSq_factor, hv]
  field_simp
  ring

end SeedCore.V5.B5Ray
