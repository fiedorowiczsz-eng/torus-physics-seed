import SeedCore.V5.Charge.UniLocalMaps
import SeedCore.V5.Charge.UniRankOrbit
import SeedCore.V5.Charge.UniRankGauge
import SeedCore.V5.Charge.UniRankDuo
import SeedCore.V5.Charge.UniRankExtent
import SeedCore.V5.Charge.ChargeCStateBound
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

open SeedCore.V5.ChargeC SeedCore.L5_DiracMaxwellTwoSpecies

/-- Restrictions imposed by product gauge symmetry, the two moment maps and
the Wilson intertwiners are separate statements. The dimension claim for the intertwiners
and the one for differentiable lifts have distinct, explicit scopes. -/
structure RepresentationReport (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop where
  colours : ∀ T : ℝ → IsoSpinor → IsoSpinor, (∀ t, ColourEquivariant (T t)) →
    ∀ u, normSq u = 1 → ∀ q : ℝ, (∀ t P D, T t (mix u P D) =
      mix u (fourierPhase (-q * t) • P) (fourierPhase (q * t) • D)) → q = 0
  adjoint : ∀ R : ℝ → Color → Color, (∀ A, R 0 A = A) →
    (∀ s t A, R (s+t) A = R s (R t A)) →
    (∀ t, AdjointEquivariant (R t)) → (∀ t, PreservesLength (R t)) →
    ∀ t A, R t A = A
  single : ∀ (d : Model Unit) (s : World n Unit), (∀ x, gaussR d s x = 0) ↔
    divergence s.2.2 = 0 ∧ (d.Q () = 0 ∨ s.1.2.2 () = 0)
  no_current : ∀ (d : Model Unit) (s : World n Unit), (∀ x, gaussR d s x = 0) →
    currentR d s.1 = 0
  tangent : ∀ (ι : Type) [Fintype ι] (d : Model ι) (q : ℝ), q ≠ 0 →
    ∀ x y : Sites n, x ≠ y → ∀ (U : Links n) (Φ : Scalar n) (A : LinkArray n),
    (∃ R F, CovariantLift d q U Φ A R F) ↔
      (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧
      (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q)
  charges : ∀ (ι : Type) [Fintype ι] (d : Model ι) (U : Links n) (Φ : Scalar n)
    (A : LinkArray n),
    (∃ Ψ : ι → DoubletField n, Law d (((U,Φ),A,Ψ),0,0) ∧
      ∃ i, d.Q i ≠ 0 ∧ Ψ i ≠ 0) ↔ ∃ i j, d.Q i * d.Q j < 0
  commutant : ∀ (b : Mode) m r y,
    (∀ T : Sites n → Internal, PointwiseCommutant (massOp b) m r y T →
      (∀ x, HermitianCharge (T x)) → GlobalScalar T) ↔ CliffordRigid n b m r y
  joint : ∀ (ι : Type) [Fintype ι] (d : Model ι) (R : JointAction n ι),
    ∀ x y : Sites n, x ≠ y → (JointGaugeTest d R ↔ R = jointPhase d)
  general : ∀ (ι : Type) [Fintype ι] (d : Model ι) (q : ℝ), q ≠ 0 →
    ∀ x y : Sites n, x ≠ y → ∀ (U : Links n) (Φ : Scalar n) (A : LinkArray n),
      (∃ S F, JointLift d q U Φ A S F) ↔
        (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧
        (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q)
  state : ∀ (ι : Type) [Fintype ι] (d : Model ι) (q : ℝ), q ≠ 0 →
    ((∃ F : State2 n → World n ι, StateCode d q F) ↔ PrimitiveSupport d q)
  observable : ∀ (ι : Type) [Fintype ι] (d : Model ι) (q : ℝ), q ≠ 0 → ∀ Φ : Scalar n,
    (∃ F, CurrentLift d q Φ F) ↔
      (∃ i j, d.Q i = -q ∧ d.Q j = q ∧
        (Subsingleton (Sites n) ∨ ∃ k l, i ≠ k ∧ j ≠ l ∧ d.Q k = -q ∧ d.Q l = q))
  regular : ∀ (ι : Type) [Fintype ι] (d : Model ι) (q : ℝ), q ≠ 0 → ∀ Φ : Scalar n,
    (∃ F, RegularCode d q Φ F) ↔ ∃ F, CurrentLift d q Φ F
  nonlocal_data : ∀ (ι : Type) [Fintype ι] (d : Model ι) (q : ℝ), q ≠ 0 →
    ∀ x y : Sites n, x ≠ y → ∀ Φ : Scalar n,
      (∃ F : State2 n → World n ι, NonlocalLift d q F) ↔ ∃ F, RegularCode d q Φ F
  faces : Nonempty (Recovery.FacesAt n) ↔ ∃ a k, a ≠ k ∧ 1 < n a ∧ 1 < n k
  measured : ∀ (L : Recovery.FacesAt n) (c : Couplings) (b : Mode) (q : ℝ), q ≠ 0 →
    c.gY = 0 → RadialU.vacuum c → IsLeast (Recovery.admissibleSizes L c b q) 4
  discrepancy : ∀ (L : Recovery.FacesAt n) (ι : Type) [Fintype ι]
    (d : Model ι) (q : ℝ), q ≠ 0 → Fintype.card ι < 4 →
    ∃ B : Finset ℝ, 0 ∈ B ∧ B.card ≤ 2*Fintype.card ι + 3 ∧ ∀ Φ F, Recovery.Prepared d q Φ F →
      ∃ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 ∧
      ∃ a x, ∃ v ∈ B, Recovery.Mismatch L d q Φ F P D E a x v
  separation : ∀ (c : Couplings) (b : Mode) (q : ℝ), q ≠ 0 →
    ∀ x y : Sites n, x ≠ y → ∀ (U : Links n) (Φ : Scalar n) (A : LinkArray n),
      let d := coprimePair c b q
      (∃ F : State2 n → World n (Fin 2), StateCode d q F) ∧
        (∀ i, d.Q i ≠ q ∧ d.Q i ≠ -q) ∧ ¬ ∃ R F, CovariantLift d q U Φ A R F
  dimension : ∀ (c : Couplings) (q : ℝ), q ≠ 0 →
    IsLeast {k : ℕ | ∃ Q : Fin k → ℝ, Nonempty (FibreEmbedding Q (-q) c.r) ∧
      Nonempty (FibreEmbedding Q q c.r)} 4

theorem representation_report (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    RepresentationReport n :=
  ⟨fun _ h _ hu _ hs => no_opposite_action h hu hs,
   fun _ hz ha he hn => adjoint_neutral hz ha he hn,
   model_single_iff,fun _ _ hg => single_source_free hg,
   fun _ _ d _ hq _ _ hxy => covariant_lift_iff d hq hxy,
   fun _ _ => model_charged_law_iff,
   pointwise_test n,fun _ _ _ _ _ _ hxy => joint_gauge_iff hxy,
   fun _ _ d _ hq _ _ hxy => joint_lift_iff d hq hxy,
   fun _ _ d _ hq => state_code_arithmetic_iff d hq,
   fun _ _ d _ hq => observable_lift_iff d hq,
   fun _ _ d _ hq => regular_code_observable_iff d hq,
   fun _ _ d _ hq _ _ hxy => nonlocal_regular_iff d hq hxy,
   Recovery.faces_iff,fun L _ b _ hq hy hv => Recovery.magnetic_minimum L b hq hy hv,
   fun L _ _ d _ hq => Recovery.magnetic_failure L d hq,
   fun c b _ hq _ _ hxy => data_vs_lift c b hq hxy,
   fun c q hq => exact_multiplicity c .chiral q hq⟩

end SeedCore.V5.Product
