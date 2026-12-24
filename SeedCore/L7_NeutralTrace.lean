import SeedCore.L7_SpatialCriterion
import SeedCore.L6_LinearContinuum

/-! # Niezależne przejście od neutralnego świadka do równań z siatek
Tu obie przesłanki kryterium granicznego realizuje konkretna rodzina Fouriera.
Daje to zarówno zgodność gładkości, jak i kontrolę lokalnych reszt. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_NeutralTrace
open SeedCore.L7_CanonicalFlow SeedCore.L7_MeshCauchy SeedCore.L7_BlockPassage SeedCore.L7_SpatialCriterion
open SeedCore.L6_LocalConsistency

open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier SeedCore.L6_LinearGauss.Fourier SeedCore.L6_VariantB.Fourier SeedCore.L6_NonlinearCoupledContinuumGate
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open Filter Topology

open scoped ContDiff
open SeedCore.L6_LocalConsistency.Local

theorem neutral_trace (z : Point) :
    traceAt 0 z = VariantB.neutral.limit 1 z.1 z.2 := by
  rw [trace_agrees linearWitness]
  rfl

theorem neutral_analytic : ContDiff ℝ ω (traceAt 0) := by
  rw [funext neutral_trace]
  exact VariantB.neutral.analytic 1

theorem neutral_spatial : SpatialRegular (traceAt 0) :=
  spatial_of_C2 (neutral_analytic.of_le le_top)

theorem neutral_mesh : MeshCauchy 0 ∧ SpatialRegular (traceAt 0) :=
  ⟨linear_canonical.1,neutral_spatial⟩

theorem neutral_unique : ∃! g : ChargeProblem 0, g.grid = trajectory 0 :=
  classical_solution neutral_mesh.1 neutral_mesh.2

theorem neutral_residual (T : ℝ) :
    ∃ C₂ C₁ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₁ ∧ ∀ t, |t| ≤ T → ∀ (r : ℝ) (N : ℕ),
      systemResidual 1 r 0 (psi (traceAt 0)) (pot (traceAt 0)) (elec (traceAt 0)) t N ≤
        C₂ * meshH N ^ 2 + |r| * C₁ * meshH N := by
  apply trace_residual neutral_mesh.1 (MeshCauchy.derives_laws neutral_mesh.1 neutral_mesh.2)
  · intro a
    exact (contDiff_apply ℝ _ a).comp (neutral_analytic.snd.fst.of_le le_top)
  · exact neutral_analytic.fst.of_le le_top

theorem all_charge_split (q : ℝ) :
    (∃ g : ChargeProblem q, SpatialRegular (fun z => g.fields z.1 z.2)) ↔
      q = 0 ∨ (q ≠ 0 ∧ MeshCauchy q ∧ SpatialRegular (traceAt q)) := by
  rw [classical_criterion]
  by_cases h : q = 0
  · subst q
    exact iff_of_true neutral_mesh (Or.inl rfl)
  · simp [h]

end SeedCore.L7_NeutralTrace
end

namespace SeedCore.L7_NeutralTrace

/-! ## Audyt zależności -/

#print axioms neutral_trace
#print axioms neutral_analytic
#print axioms neutral_spatial
#print axioms neutral_mesh
#print axioms neutral_unique
#print axioms neutral_residual
#print axioms all_charge_split

end SeedCore.L7_NeutralTrace
