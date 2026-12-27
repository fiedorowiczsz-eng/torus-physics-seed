import SeedCore.V5.Monopole.B3Boundary
import SeedCore.V5.Monopole.B3HomHomotopy
import SeedCore.V5.Monopole.B3IntWinding

/-!
# Topological flux

B3Hom computes the density and proves homotopy invariance by differentiation.
B3Int proves integrality. B3Quantized.quantized links the integer to the physical
flux, and B3Continuous.invariant applies to continuous homotopies.
B3Flux.half_connection_counterexample tests the role of energy.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BPSTopologicalDegree

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open B3Continuous B3Quantized B3Flux MeasureTheory

/-- Charge one can be certified on a single enclosing sphere without imposing
a pointwise ansatz on the fields or a value for the limiting flux. -/
theorem one_enclosing_sphere {p : SpatialFields} {R : ℝ}
    (hp : RegularFields p) (hi : Integrable (spatialMass p)) (hv : Vacuum p)
    (b : Boundary p R) (hu : ∀ x : Space, R ≤ ‖x‖ → p.higgs x ≠ 0)
    (ha : ∀ y : B3Int.Sphere, unitHiggs p (R • (y:Space)) ≠ -(y:Space)) :
    FluxSector 1 p ∧ 1 ≤ spatialEnergy p ∧ Function.Surjective b.map ∧
    (∃ x : Space, ‖x‖ < R ∧ p.higgs x = 0) ∧
    ∀ S ≥ R, kroneckerCharge (unitHiggs p) S = 1 := by
  have hd : topDegree b.map = 1 :=
    (chord b.map (ContinuousMap.id B3Int.Sphere) ha).trans identity
  obtain ⟨k,hk,_⟩ := sector_integer hp hi hv
  have he : (k : ℝ) = 1 :=
    (exterior hk hv b.radius.le hu).2.1.symm.trans ((b.integral hp.2).symm.trans hd)
  rw [he] at hk
  refine ⟨hk,by simpa using spatial_energy_lower hk,
    onto _ (hd.symm ▸ one_ne_zero),?_,fun S hS => ?_⟩
  · obtain ⟨x,hx⟩ := forces_zero hk hv one_ne_zero
    exact ⟨x,lt_of_not_ge (fun h => hu x h hx),hx⟩
  · exact (exterior hk hv (b.radius.le.trans hS) (fun x hx => hu x (hS.trans hx))).1

theorem bps :
    FluxSector 1 monopole ∧ ∀ R : ℝ, 0 < R →
      kroneckerCharge (unitHiggs monopole) R = 1 ∧ sphereDegree monopole R = 1 :=
  ⟨monopole_sector_from_kronecker,fun _ h => ⟨monopole_kronecker_charge h,monopole_degree h⟩⟩

end SeedCore.V5.BPSTopologicalDegree
