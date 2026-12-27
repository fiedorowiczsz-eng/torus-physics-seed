import SeedCore.V5.Optics.B5Stationary

/-! The first variation and the asymptote uniquely determine the
scattering ray once the origin of arclength is fixed at the turn. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Stationary
open SeedCore.V5.B5Ray SeedCore.V5.B5Bend
open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_SUNConfinementAndOpticalMetric SeedCore.L5_UnifiedEYMHPlebanski
open scoped ContDiff

variable {n dn : ℝ → ℝ} {b : ℝ}

variable (E : Outer n dn b) {x : ℝ → Plane}

def incident (h : Crossing n b E.cut x) : Incidence n dn b where
  x := coord 0 x
  y := coord 1 x
  vx := coord 0 (deriv x)
  vy := coord 1 (deriv x)
  law := from_variation E h
  left := h.2.2.1
  height := h.2.2.2.1
  forward := h.2.2.2.2.1
  transverse := h.2.2.2.2.2

theorem path_incident (h : Crossing n b E.cut x) :
    path (incident E h) = x := by
  funext t
  ext i
  fin_cases i <;> rfl

theorem iff_incident (hn : Tendsto n atTop (𝓝 1)) :
    Crossing n b E.cut x ↔ ∃ P : Incidence n dn b, path P = x := by
  refine ⟨fun h => ⟨_,path_incident E h⟩,?_⟩
  rintro ⟨P,rfl⟩
  exact to_variation E hn P

theorem at_turn_iff (P : Incidence n dn b) : AtTurn (path P) ↔ deriv P.r 0 = 0 := by
  simp only [AtTurn,path_norm]

theorem unique_crossing (hn : Tendsto n atTop (𝓝 1)) :
    ∃! X : ℝ → Plane, Crossing n b E.cut X ∧ AtTurn X := by
  obtain ⟨P,hP,hU⟩ := E.incident_ivp hn
  refine ⟨path P,⟨to_variation E hn P,(at_turn_iff P).mpr hP⟩,?_⟩
  rintro X ⟨hX,ht⟩
  obtain ⟨Q,rfl⟩ := (iff_incident E hn).mp hX
  exact congrArg path (hU Q ((at_turn_iff Q).mp ht))

theorem crossing_scattering (hn : Tendsto n atTop (𝓝 1)) (h : Crossing n b E.cut x) :
    (∀ s, opticalAngularMomentum n (coord 0 x) (coord 1 x)
      (coord 0 (deriv x)) (coord 1 (deriv x)) s = -b) ∧
    ∃ a : ℝ, E.cut < a ∧ a * n a = b ∧ (∀ t, a ≤ ‖x t‖) ∧
      Integrable (curvature (coord 0 x) (coord 1 x)) ∧
      IntegrableOn (polarDensity n b) (Ioi a) ∧
      (∫ s, curvature (coord 0 x) (coord 1 x) s) =
        2 * (∫ r in Ioi a, polarDensity n b r) - π := by
  let P := incident E h
  let Q := P.toRay E hn
  have he := Q.scattering_formula
  rw [Q.rate_curvature] at he
  refine ⟨P.impact hn,E.radius 0,E.radius_gt 0,E.turn_eq,fun t => ?_,he.1,he.2.1,he.2.2⟩
  have hh : ‖x t‖ = Q.r t := by rw [plane_norm]; rfl
  rw [hh,← Q.radius_q]
  by_cases hq : Q.q t = 0
  · rw [hq]
  exact (E.turn_lt hq).le

end SeedCore.V5.B5Stationary
