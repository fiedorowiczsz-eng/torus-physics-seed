import SeedCore.V5.Optics.B5RayEuler
import SeedCore.V5.Optics.B5RayLocalODE
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The actual second-order initial-value problem. The explicit acceleration is
deduced from the optical momentum law. The optical momentum law conversely
follows from the first-order system. Speed one is propagated, not inserted
into the definition of a solution.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {n : E → ℝ} {x v : ℝ → E} {t s : ℝ} {I : Set ℝ} {φ : ℝ → E × E}

/-- Acceleration as a vector-valued function of position and velocity. -/
def acceleration (n : E → ℝ) (x v : E) : E :=
  (n x)⁻¹ • (∇ n x - ⟪∇ n x, v⟫ • v)

def rayField (n : E → ℝ) (z : E × E) : E × E :=
  (z.2, acceleration n z.1 z.2)

theorem gradient_contDiffAt {q : E} (hn : ContDiffAt ℝ 2 n q) :
    ContDiffAt ℝ 1 (∇ n) q := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ n) q := hn.fderiv_right le_rfl
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp q hd

theorem rayField_contDiffAt {z : E × E} (hn : ContDiffAt ℝ 2 n z.1) (hp : 0 < n z.1) :
    ContDiffAt ℝ 1 (rayField n) z := by
  have hx : ContDiffAt ℝ 1 (@Prod.fst E E) z := contDiff_fst.contDiffAt
  have hv : ContDiffAt ℝ 1 (@Prod.snd E E) z := contDiff_snd.contDiffAt
  have hg := (gradient_contDiffAt hn).comp z hx
  have h₁ : ContDiffAt ℝ 1 n z.1 := hn.of_le one_le_two
  exact hv.prodMk (((h₁.comp z hx).inv hp.ne').smul (hg.sub ((hg.inner ℝ hv).smul hv)))

omit [CompleteSpace E] in
/-- The nonzero factor in the product rule can be divided out. -/
theorem derivative_of_scaled {c : ℝ → ℝ} {dc : ℝ} {d : E} (hc : HasDerivAt c dc t)
    (hne : c t ≠ 0) (hd : HasDerivAt (fun u => c u • v u) d t) :
    HasDerivAt v ((c t)⁻¹ • (d - dc • v t)) t := by
  have hi := (hc.inv hne).smul hd
  refine (hi.congr_deriv ?_).congr_of_eventuallyEq ?_
  · change (c t)⁻¹ • d + (-dc / c t ^ 2) • c t • v t = _
    rw [smul_sub, smul_smul, smul_smul,
      show -dc / c t ^ 2 * c t = -((c t)⁻¹ * dc) by field_simp, neg_smul, sub_eq_add_neg]
  · filter_upwards [hc.continuousAt.eventually (eventually_ne_nhds hne)] with u hu
    exact (inv_smul_smul₀ hu (v u)).symm

/-- At each point the product rule is equivalent to the acceleration law.
A derivative of velocity need not be assumed for this implication. -/
theorem ray_product_iff (hx : HasDerivAt x (v t) t)
    (hn : DifferentiableAt ℝ n (x t)) (hp : 0 < n (x t)) :
    HasDerivAt (fun u => n (x u) • v u) (∇ n (x t)) t ↔
      HasDerivAt v (acceleration n (x t) (v t)) t := by
  have hc := index_hasDerivAt hn hx
  refine ⟨fun h => derivative_of_scaled hc hp.ne' h, fun h => ?_⟩
  refine (hc.smul h).congr_deriv ?_
  change n (x t) • acceleration n (x t) (v t) + ⟪∇ n (x t), v t⟫ • v t = _
  rw [acceleration, smul_inv_smul₀ hp.ne', sub_add_cancel]

theorem IsRayOn.velocity (h : IsRayOn n x v I)
    (hn : ∀ t ∈ I, DifferentiableAt ℝ n (x t)) (hp : ∀ t ∈ I, 0 < n (x t))
    (t : ℝ) (ht : t ∈ I) : HasDerivAt v (acceleration n (x t) (v t)) t :=
  (ray_product_iff (h t ht).1 (hn t ht) (hp t ht)).mp (h t ht).2

theorem IsRayOn.solves (h : IsRayOn n x v I)
    (hn : ∀ t ∈ I, DifferentiableAt ℝ n (x t)) (hp : ∀ t ∈ I, 0 < n (x t)) :
    SolvesOn (rayField n) (fun u => (x u, v u)) I :=
  fun t ht => (h t ht).1.prodMk (h.velocity hn hp t ht)

theorem field_position (h : SolvesOn (rayField n) φ I) (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (fun u => (φ u).1) (φ t).2 t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (h t ht)

theorem field_velocity (h : SolvesOn (rayField n) φ I) (t : ℝ) (ht : t ∈ I) :
    HasDerivAt (fun u => (φ u).2) (acceleration n (φ t).1 (φ t).2) t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (h t ht)

theorem solves_iff_ray (hn : ∀ t ∈ I, DifferentiableAt ℝ n (φ t).1)
    (hp : ∀ t ∈ I, 0 < n (φ t).1) :
    SolvesOn (rayField n) φ I ↔
      IsRayOn n (fun u => (φ u).1) (fun u => (φ u).2) I := by
  refine ⟨fun h t ht => ⟨field_position h t ht, ?_⟩, fun h => h.solves hn hp⟩
  exact (ray_product_iff (v := fun u => (φ u).2) (field_position h t ht)
    (hn t ht) (hp t ht)).mpr (field_velocity h t ht)

/-- Explicit second-order equation on a stationary unit-speed segment. -/
theorem stationary_second_order {a b : ℝ} (h : RegularSegment n x a b)
    (hu : ∀ t ∈ Icc a b, ‖deriv x t‖ = 1) :
    Stationary n x a b ↔ ∀ t ∈ Ioo a b,
      HasDerivAt (deriv x) ((n (x t))⁻¹ •
        (∇ n (x t) - ⟪∇ n (x t), deriv x t⟫ • deriv x t)) t := by
  rw [stationary_iff_arc h hu]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  have hc := Ioo_subset_Icc_self ht
  exact ray_product_iff (v := deriv x) (h.diff t hc).hasDerivAt
    ((h.index t hc).differentiableAt one_ne_zero) (h.positive t hc)

end SeedCore.V5.B5Ray
