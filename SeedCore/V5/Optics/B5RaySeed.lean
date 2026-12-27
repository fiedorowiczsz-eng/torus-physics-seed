import SeedCore.V5.Optics.B5RayIVP
import SeedCore.L5_SharpCFLAndFermatRay
import SeedCore.V5.Optics.B5RayPlane
import Mathlib.Topology.Order.IntermediateValue

/-!
Comparison with the scalar planar SEED interface. The original definition
requires an everywhere positive radius and is therefore stronger than the
spatial equation for a medium regular at the centre.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval

open SeedCore.L5_SharpCFLAndFermatRay

variable {ρ d : ℝ → ℝ} {x v : ℝ → Plane} {q w : Plane}

/-- This is exactly the signed angular momentum used in the SEED curvature
identity, with x-coordinate first and y-coordinate second. -/
theorem seed_angular (ρ : ℝ → ℝ) (x v : ℝ → Plane) (t : ℝ) :
    opticalAngularMomentum ρ (coord 0 x) (coord 1 x) (coord 0 v) (coord 1 v) t =
      angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1) (radial ρ) (x t) (v t) := by
  rw [opticalAngularMomentum, angular, radial, plane_norm]
  rfl

/-- A radius at which the index vanishes separates the two regions in the
SEED predicate. Competing global solutions starting outside stay outside. -/
theorem seed_radius_barrier {R s : ℝ}
    (h : IsFermatSphericalRay ρ d (coord 0 x) (coord 1 x) (coord 0 v) (coord 1 v))
    (hR : ρ R = 0) (hs : R < ‖x s‖) (t : ℝ) : R < ‖x t‖ := by
  have hc : Continuous x := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    obtain ⟨_, _, h₁, h₂, _⟩ := h u
    exact ((plane_derivative (x := x) (t := u) (w := v u)).mpr ⟨h₁, h₂⟩).continuousAt
  by_contra! hle
  obtain ⟨u, hu⟩ := intermediate_value_univ t s hc.norm (show R ∈ Icc ‖x t‖ ‖x s‖ from ⟨hle, hs.le⟩)
  have he : ρ ‖x u‖ ≠ 0 := by
    rw [plane_norm]
    exact (h u).2.1
  exact he ((congrArg ρ hu).trans hR)

/-- Two-way translation. Only derivatives at radii visited by the ray
are used. In particular no smooth extension through a horizon is assumed. -/
theorem seed_iff_ray
    (hd : ∀ t, x t ≠ 0 → HasDerivAt ρ (d ‖x t‖) ‖x t‖) :
    IsFermatSphericalRay ρ d (coord 0 x) (coord 1 x) (coord 0 v) (coord 1 v) ↔
      (∀ t, x t ≠ 0 ∧ ρ ‖x t‖ ≠ 0) ∧ IsRayOn (radial ρ) x v univ := by
  simp only [IsFermatSphericalRay, coord, ← plane_norm, norm_pos_iff]
  constructor
  · intro h
    refine ⟨fun t => ⟨(h t).1, (h t).2.1⟩, ?_⟩
    intro t _
    obtain ⟨ht, _, hx, hy, hpx, hpy⟩ := h t
    refine ⟨plane_derivative.mpr ⟨hx, hy⟩, ?_⟩
    rw [gradient_radial_of_hasDerivAt ht (hd t ht)]
    exact plane_derivative.mpr ⟨hpx, hpy⟩
  · rintro ⟨hne, hr⟩ t
    obtain ⟨ht, hn⟩ := hne t
    obtain ⟨hx, hp⟩ := hr t (mem_univ t)
    rw [gradient_radial_of_hasDerivAt ht (hd t ht)] at hp
    exact ⟨ht, hn, (plane_derivative.mp hx).1, (plane_derivative.mp hx).2,
      (plane_derivative.mp hp).1, (plane_derivative.mp hp).2⟩

theorem seed_iff_ray_of_smooth (hn : ContDiff ℝ 2 (radial ρ : Plane → ℝ))
    (hp : ∀ x : Plane, 0 < radial ρ x) :
    IsFermatSphericalRay ρ (deriv ρ) (coord 0 x) (coord 1 x) (coord 0 v) (coord 1 v) ↔
      (∀ t, x t ≠ 0) ∧ IsRayOn (radial ρ) x v univ := by
  rw [seed_iff_ray (fun t ht =>
    (profile_differentiableAt ht (hn.differentiable two_ne_zero _)).hasDerivAt)]
  exact and_congr_left' ⟨fun h t => (h t).1, fun h t => ⟨h t, (hp _).ne'⟩⟩

/-- Existence and uniqueness in the SEED convention. Nonzero signed
initial angular momentum rules out contact with the centre at any time. -/
theorem existsUnique_seed (hn : ContDiff ℝ 2 (radial ρ : Plane → ℝ))
    (hp : ∀ x : Plane, 0 < radial ρ x) (hw : ‖w‖ = 1)
    (hL : angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1) (radial ρ) q w ≠ 0)
    (s : ℝ) :
    ∃! X : ℝ → Plane, X s = q ∧ deriv X s = w ∧
      IsFermatSphericalRay ρ (deriv ρ) (coord 0 X) (coord 1 X)
        (coord 0 (deriv X)) (coord 1 (deriv X)) := by
  obtain ⟨X, hX, hu⟩ := existsUnique_global_secondOrder hn hp q hw s
  have he (Y : ℝ → Plane) := secondOrder_iff_ray (x := Y) (I := univ)
    (q := q) (w := w) (s := s) (n := radial ρ)
    (fun _ _ => hn.differentiable two_ne_zero _) (fun _ _ => hp _)
  have hr := ((he X).mp hX).2.2
  have hL' : angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
      (radial ρ) (X s) (deriv X s) ≠ 0 := by rwa [hX.1, hX.2.1]
  have hx := hr.avoids_center isOpen_univ isPreconnected_univ
    (fun _ _ => hn.differentiable two_ne_zero _) (mem_univ s) hL'
  refine ⟨X, ⟨hX.1, hX.2.1, (seed_iff_ray_of_smooth hn hp).mpr
    ⟨fun t => hx t (mem_univ _), hr⟩⟩, ?_⟩
  rintro Y ⟨hy, hv, hY⟩
  exact hu Y ((he Y).mpr ⟨hy, hv, ((seed_iff_ray_of_smooth hn hp).mp hY).2⟩)

end SeedCore.V5.B5Ray
