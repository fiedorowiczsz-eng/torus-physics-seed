import SeedCore.V5.Unification.UniSystem
import SeedCore.V5.Architecture.UniArchitecture
import SeedCore.V5.LiePotential.UniCoverSigned
import SeedCore.V5.Charge.UniRepresentation
import SeedCore.V5.Unification.UniOneFlow
import SeedCore.V5.Sector.UniRotMaxwell
import SeedCore.V5.Witness.UniOutside
import SeedCore.V5.Unification.GrowthUContinuation
import SeedCore.V5.Unification.GrowthUFlat
import SeedCore.V5.Unification.GrowthURates
import SeedCore.V5.Unification.GrowthUSaturation
import SeedCore.V5.Unification.GrowthUSharp
import SeedCore.V5.LiePotential.LieAGaussLoss
import SeedCore.V5.LiePotential.LieANoether
import SeedCore.V5.LiePotential.LieAPulse
import SeedCore.V5.LiePotential.LieARadialCriterion
import SeedCore.V5.LiePotential.LieARadialGauge
import SeedCore.V5.LiePotential.LieASeparation
import SeedCore.V5.LiePotential.LieAYukawa
import SeedCore.V5.LiePotential.BchAResults
import SeedCore.V5.Charge.ChargeCActive
import SeedCore.V5.Charge.ChargeCSignTwist
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory (OneFlow)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)

/-- The three architectures, the exact charge restrictions and the two
archived Maxwell systems on any finite torus. Field strength, neutrality
and evenness of a period are not hypotheses of the two-species lift. -/
structure HamiltonianResults (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop where
  lie : ∀ c q, Geometry.AlgebraReport c q n
  orientation : ∀ (q : ℝ) (A : Color),
    LieA.transport (-q) A = NormedSpace.exp (((-Complex.I) * (q : ℂ)) • A.val)
  costs : 1 < n 0 → 1 < n 1 → ∀ q : ℝ, q ≠ 0 → ∀ (c : Couplings)
    (s : LieA.Space n), s.1.1.1 = 0 →
    Geometry.costs c q s = Set.Ici (3 * (n 2 : ℝ) * Real.pi^2 / 2)
  faces : ∀ c r, Geometry.FaceReport c r n
  product : ∀ (ι : Type) [Fintype ι] (d : Model ι), FullHamiltonian d n
  charges : RepresentationReport n
  compact : ∀ q : ℝ, q ≠ 0 → ∀ A : LinkArray n,
    Outside q A ↔ ∃ i j x, Real.pi/2 < |q * flux A i j x|
  one : ∀ (c : Couplings) b q (bg : Sites n → ℝ), c.gY = 0 → vacuum c →
    ∀ (s : State n) (z : ℝ → State n), OneFlow c.m c.r q bg s z ↔
      Certified (quartet c b q) (oneState s) 0 (oneState ∘ z) ∧
      Level (quartet c b q) q bg (oneState s)
  two : ∀ u (hu : normSq u = 1) (c : Couplings) b q, c.gY = 0 → vacuum c →
    ∀ w : State2 n, let d := quartet c b q
    ∃! z : ℝ → World n Four, Certified d (storeAt hu d w) 0 z ∧
      embeddedJRMaxwell u c.m c.r 0 q (detector ∘ z)
        (fun t => (z t).1.2.1) (fun t => (z t).2.2) ∧
      ∃ r : ℝ → State2 n, r 0 = w ∧ MaxwellPath c q r ∧
        ∀ t, z t = storeAt hu d (r t) ∧ FrozenState c b q u (r t) (z t)

theorem unified_hamiltonian : HamiltonianResults n :=
  ⟨Geometry.algebra_report,Geometry.signed_transport,fun ha hb _ => Geometry.signed_costs ha hb,
    Geometry.face_report,fun _ _ => one_hamiltonian,
    representation_report n,fun _ hq => outside_iff hq,oneFlow_iff,fun _ hu => arbitrary_axis hu⟩

end SeedCore.V5
