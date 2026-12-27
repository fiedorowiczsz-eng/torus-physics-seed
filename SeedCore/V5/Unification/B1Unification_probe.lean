import SeedCore.V5.Unification.B1UnifiedHamiltonian_probe
import SeedCore.V5.Unification.B1InvariantSector_probe
import SeedCore.V5.Unification.B1NeutralWitness_probe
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

open SeedCore.V5.Synthesis SeedCore.V5.PullGrid
open Real (pi)

/-- Fixed, nonzero parameters on a loop-free 4×3×3 grid. -/
def specimen : Couplings := PairN.params 1 1 (by norm_num)

theorem specimen_charge : pi/4 ≠ 0 ∧ 8*(pi/4)^2 ≤ pi^2 := by
  constructor
  · positivity
  · nlinarith only [sq_nonneg pi]

/-- At the same positive value of the quartic coupling and nonzero charge,
the small experiment is exact for the cap and the other experiment
violates both compact force identities on a nonempty open time interval. -/
theorem specimen_experiments {u : SeedPair} (hu : normSq u = 1) (b : Mode) (M : ℝ) :
    (∃! z, Driven hu box_even specimen b (pi/4) z ∧ CapMatch u (pi/4) specimen z) ∧
    ∃ v, ∃! w, Injected hu box_even specimen b (pi/4) M v w := by
  have hc := one_model hu box_even specimen b (pi/4) rfl
    (Or.inr (by norm_num [specimen,PairN.params])) specimen_charge.1
  obtain ⟨z,hz,huniq⟩ := hc.excitation
  have cap := hz.2.2.2.2.2.2.2 rfl rfl specimen_charge.2
  exact ⟨⟨z,⟨hz,cap⟩,fun y h => huniq y h.1⟩,hc.large M⟩

/-- Only the replicated experiments require an even first period.
The gauge, reduction, completeness and finite test results do not. -/
structure Unification : Prop where
  geometry : ∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)], HamiltonianResults n
  sector : ∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)], SectorResults n
  witnesses : ∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)], WitnessResults n
  common : ∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] u (hu : normSq u = 1)
    (h : Even (n 0)) (c : Couplings) b q, c.gY = 0 → vacuum c → q ≠ 0 →
    CommonHamiltonian hu h c b q
  preset : ∀ u (hu : normSq u = 1) b,
    ∃! w, Programmed hu box_even specimen b (pi/4) 0 1 80 w ∧ TwoWindows w
  self_driven : ∀ u (hu : normSq u = 1) b,
    (∃! z, Twist.Induced hu specimen b (pi/4) (1/2) z ∧ CapMatch u (pi/4) specimen z) ∧
    ∃! z, Twist.Induced hu specimen b (pi/4) 4 z ∧ Twist.Filled u specimen z
  example_grid : Fintype.card (Sites box) = 36 ∧ Separated box ∧
    ∀ u (hu : normSq u = 1) b M,
      (∃! z, Driven hu box_even specimen b (pi/4) z ∧ CapMatch u (pi/4) specimen z) ∧
      ∃ v, ∃! w, Injected hu box_even specimen b (pi/4) M v w

/-- Research 37A, single entry point. Expanding the projections exposes
the precise hypotheses. There are no free dynamical or sector premises. -/
theorem initial_data_unification : Unification :=
  ⟨fun _ _ => unified_hamiltonian,fun _ _ => invariant_sector,fun _ _ => neutral_witness,
    fun _ _ => neutral_witness.single_model,
    fun _ hu b => concrete_run hu box_even specimen b rfl rfl
      (Or.inr (by norm_num [specimen,PairN.params])),
    fun _ hu => Twist.same_zero_fields hu,
    box_card,box_separated,fun _ hu => specimen_experiments hu⟩

end SeedCore.V5
