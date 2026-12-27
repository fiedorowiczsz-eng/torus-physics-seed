import SeedCore.V5.Optics.B5Barrier

/-!
One variational boundary problem with no velocity condition at infinity,
no differential equation and no assumed turning radius. The angle read
from the outgoing tangent is both an improper polar integral and a
curvature integral over the stationary curve.
-/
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

def Measurement (n : ℝ → ℝ) (M b C : ℝ) (x : ℝ → Plane) : Prop :=
  ∃ a U V : ℝ, b/2 < a ∧ a * n a = b ∧ (∀ t, a ≤ ‖x t‖) ∧
    Tendsto (coord 0 (deriv x)) atTop (𝓝 U) ∧ Tendsto (coord 1 (deriv x)) atTop (𝓝 V) ∧
    Tendsto (fun s => U * coord 1 x s - V * coord 0 x s) atTop (𝓝 b) ∧
    Integrable (curvature (coord 0 x) (coord 1 x)) ∧ IntegrableOn (polarDensity n b) (Ioi a) ∧
    arccos U = (∫ s, curvature (coord 0 x) (coord 1 x) s) ∧ arccos U < π / 2 ∧
    arccos U = 2 * (∫ r in Ioi a, polarDensity n b r) - π ∧
    |arccos U - (∫ t, deflectionIntegrand 1 M b t)| ≤ 36 * π * (M/b)^2 ∧
    |arccos U - (4*M/b + C * (M/b)^2)| ≤ 512 * π * (M/b)^3

theorem schwarzschild_stationary {M b : ℝ} (hM : 0 ≤ M) (hb : 0 < b) (hw : 16*M ≤ b) :
    (∃! x : ℝ → Plane, Incoming (schwIndex M) b x ∧ AtTurn x) ∧
    ∀ x : ℝ → Plane, Incoming (schwIndex M) b x →
      Measurement (schwIndex M) M b (15*π/4) x := by
  let H := schw_model hM hb hw
  refine ⟨unique_from_positions H.outer H.normalized,fun x hx => ?_⟩
  have hc := (incoming_iff H.outer H.normalized).mp hx
  let P := incident H.outer hc
  obtain ⟨a,ha,he,hmin,hi,hp,hδ⟩ := (crossing_scattering H.outer H.normalized hc).2
  obtain ⟨_,U,V,_,_,ht,ht',h₀,_,_,hm,hl,_,hB,h₂,_⟩ :=
    ((schwarzschild_from_infinity hM hb hw).2 P).2.2
  refine ⟨a,U,V,ha,he,hmin,ht,ht',h₀,hi,hp,hm,hl,?_,hB,h₂⟩
  exact hm.trans hδ

theorem ppn_stationary {M b : ℝ} (hM : 0 ≤ M) (hb : 0 < b) (hw : 16*M ≤ b) :
    (∃! x : ℝ → Plane, Incoming (fun r => opticalIndex 1 (-M/r)) b x ∧ AtTurn x) ∧
    ∀ x : ℝ → Plane, Incoming (fun r => opticalIndex 1 (-M/r)) b x →
      Measurement (fun r => opticalIndex 1 (-M/r)) M b (4*π) x := by
  have hγ : (-1:ℝ) ≤ 1 := by norm_num
  let H := ppn_model hγ hM hb (gr_weak_region hw)
  refine ⟨unique_from_positions H.outer H.normalized,fun x hx => ?_⟩
  have hc := (incoming_iff H.outer H.normalized).mp hx
  let P := incident H.outer hc
  obtain ⟨a,ha,he,hmin,hi,hp,hδ⟩ := (crossing_scattering H.outer H.normalized hc).2
  obtain ⟨_,U,V,_,_,ht,ht',h₀,_,_,hm,hl,_,hB,_,_⟩ :=
    ((ppn_from_infinity hγ hM hb (gr_weak_region hw)).2 P).2.2
  refine ⟨a,U,V,ha,he,hmin,ht,ht',h₀,hi,hp,hm,hl,hm.trans hδ,?_,?_⟩
  · norm_num [paramScale] at hB
    convert hB using 1
    ring
  · let Q := P.toRay H.outer H.normalized
    have hh := ppn_one_exact hM hb hw Q
    rw [Q.rate_curvature] at hh
    rw [hm]
    exact hh

end SeedCore.V5.B5Stationary
