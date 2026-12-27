import SeedCore.V5.Witness.UniWitnessCommon
import SeedCore.V5.Witness.TwistExamples
import SeedCore.V5.Witness.UniDuoSignal
import SeedCore.V5.Witness.UniPairMatched
import SeedCore.V5.Witness.PairNConjugation
import SeedCore.V5.Witness.PairNEdge
import SeedCore.V5.Witness.PairNInformation
import SeedCore.V5.Witness.PairNInitial
import SeedCore.V5.Witness.PairNSharp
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

open SeedCore.V5.SignLock SeedCore.V5.PullGrid
open Real (pi)

/-- Initial flux, spontaneous excitation, unbounded targets, agreement
with the compact cap where applicable, and impossibility outside.
The first period restriction is attached only to the replicated launches. -/
structure WitnessResults (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop where
  single_model : ∀ u (hu : normSq u = 1) (h : Even (n 0)) (c : Couplings) b q,
    c.gY = 0 → vacuum c → q ≠ 0 → Synthesis.CommonHamiltonian hu h c b q
  winding : ∀ u (hu : normSq u = 1) b q C, q ≠ 0 → 0 < C →
    ∀ l v (hl : 0 ≤ l), l = 0 ∨ v^2 = 1 →
      ∃! z, Twist.Induced hu (PairN.params l v hl) b q C z
  winding_initial : ∀ u (hu : normSq u = 1) b q C, q ≠ 0 → 0 < C →
    ∀ l v (hl : 0 ≤ l), l = 0 ∨ v^2 = 1 → ∀ z,
      Twist.Induced hu (PairN.params l v hl) b q C z ↔
        z 0 = Twist.startAt hu (PairN.params l v hl) b q C ∧
        Motion (quartet (PairN.params l v hl) b q) z
  winding_envelope : ∀ u (hu : normSq u = 1) b q, q ≠ 0 →
    ∀ l v (hl : 0 ≤ l), l = 0 ∨ v^2 = 1 → ∀ M : ℝ, 0 < M →
      ((∃ C : ℝ, 0 < C ∧ ∃! z, Twist.Induced hu (PairN.params l v hl) b q C z ∧
        ∃ t : ℝ, 0 < t ∧ M < |q * Synthesis.field (z t)|) ↔ M < 10*pi/3)
  arbitrary : ∀ q F : ℝ, ∃ z : LightU.Path,
    (∀ (l : ℝ) (hl : 0 ≤ l) (b : Mode), LightU.Unified l hl b q (LightU.bias F) z) ∧
      LightU.ExactFlux q F z
  shared : ∀ (c : Couplings) b q F, c.gY = 0 → vacuum c →
    ∃! w : ℝ → Slab.Variables, Slab.Shared c b q (Slab.datum F) w ∧ Slab.induction (w 0) = F
  initial : ∀ u (hu : normSq u = 1) (h : Even (n 0)) (c : Couplings) b q,
    c.m = 0 → c.r = 0 → c.gY = 0 → vacuum c → ∀ v w, Experiment hu h c b q v w ↔
      w 0 = view hu (duo c b q) (start h v) ∧ Motion (duo c b q) w
  witnesses : ∀ u (hu : normSq u = 1) (h : Even (n 0)) b q, q ≠ 0 →
    ∀ lam scale (hl : 0 ≤ lam), lam = 0 ∨ scale^2 = 1 → ∀ M,
      Experiments hu h (PairN.params lam scale hl) b q M
  reach : ∀ u (hu : normSq u = 1) (h : Even (n 0)) (c : Couplings) b q,
    c.m = 0 → c.r = 0 → c.gY = 0 → vacuum c → q ≠ 0 → ∀ B,
    ∃ v, |v - 2*B| ≤ Slab.width c.r q ∧ ∃! w : ℝ → Duo n, Experiment hu h c b q v w ∧
      signal (w 0) = 0 ∧ signal (w (pi/4)) = B ∧
      (2*pi < |q*B| → Outside q (w (pi/4)).1.2.1)
  massive : ∀ (h : Even (n 0)) (c : Couplings) b q B,
    q ≠ 0 → c.gY = 0 → vacuum c →
    (∃! z, ReplicatedLaunch h c b q 0 z ∧ Excitation h c b q z) ∧
    ∃ v, |v - 2*B| ≤ Slab.width c.r q ∧
      ∃! z, ReplicatedLaunch h c b q v z ∧ signal (z (pi/4)) = B ∧
        (2*pi < |q*B| → Outside q (z (pi/4)).1.2.1) ∧
        (Slab.width c.r q < |2*B| → (z 0).2.2 ≠ 0)

theorem neutral_witness : WitnessResults n :=
  ⟨fun _ hu => Synthesis.one_model hu,
    fun _ hu b _ _ hq hC _ _ _ hv => Twist.self_driven hu b hq hC hv,
    fun _ _ _ _ _ hq hC _ _ _ hv _ => Twist.self_iff hq hC hv,
    fun _ hu b _ hq _ _ _ hv _ hM => Twist.envelope_iff hu b hq hv hM,
    LightU.any_flux,Slab.shared_family,
    fun _ hu h _ _ _ => axis_initial_iff hu h,
    fun _ hu h b q hq _ _ => experiments hu h b q hq,
    fun _ hu h _ b _ => SignLock.reach hu h b,
    fun h c b _ => joint_witnesses h c b⟩

end SeedCore.V5
