import SeedCore.V5.Witness.UniWitnessPreset
import SeedCore.V5.Unification.UniSystem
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

namespace SeedCore.V5.Synthesis

open SeedCore.V5.Product SeedCore.V5.SignLock SeedCore.V5.PullGrid SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.V5.B1Restrict (densityAligned currentAligned scalarBalanced halfBranch capEnergy capMagnetic)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding join pi
open Topology
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {u : SeedPair} (hu : normSq u = 1)
  {c : Couplings} {b : Mode} {q v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

/-- A *fixed* Hamiltonian on a fixed lattice. The model, the observer
and all couplings are the same in every field of this proposition. -/
structure CommonHamiltonian (h : Even (n 0)) (c : Couplings) (b : Mode) (q : ℝ) : Prop where
  full : FullHamiltonian (quartet c b q) n
  maxwell : ∀ s : State2 n, let d := quartet c b q
    ∃! w : ℝ → World n Four, Certified d (storeAt hu d s) 0 w ∧
      embeddedJRMaxwell u c.m c.r 0 q (detector ∘ w)
        (fun t => (w t).1.2.1) (fun t => (w t).2.2) ∧
      ∃ r : ℝ → State2 n, r 0 = s ∧ MaxwellPath c q r ∧
        ∀ t, w t = storeAt hu d (r t) ∧ FrozenState c b q u (r t) (w t)
  initial : ∀ v w, Realized hu h c b q v w ↔
    w 0 = put hu c b q (start h v) ∧ Motion (quartet c b q) w
  excitation : ∃! w, Driven hu h c b q w
  large : ∀ M, ∃ v, ∃! w, Injected hu h c b q M v w
  explicit : ∀ M N v, sufficient c.r q M N ≤ v →
    ∃! w, Programmed hu h c b q M N v w ∧ Visits q M N w
  target : ∀ B, ∃ v, |v - 2*B| ≤ Slab.width c.r q ∧ ∃! w,
    Realized hu h c b q v w ∧ field (w (pi/4)) = B ∧
    (2*pi < |q*B| → Outside q (w (pi/4)).1.2.1) ∧
    (Slab.width c.r q < |2*B| → (w 0).2.2 ≠ 0)

theorem one_model (h : Even (n 0)) (c : Couplings) (b : Mode) (q : ℝ)
    (hy : c.gY = 0) (hv : vacuum c) (hq : q ≠ 0) : CommonHamiltonian hu h c b q := by
  refine ⟨one_hamiltonian _,arbitrary_axis hu c b q hy hv,initial_iff hu h hy hv b q,
    driven hu h c b hy hv hq,injected hu h c b hy hv hq,
    repetitions hu h c b hy hv hq,?_⟩
  intro B
  obtain ⟨_,v,hd,z,⟨hz,ht,ho,he⟩,_⟩ := joint_witnesses h c b B hq hy hv
  have hw := realize hu hy hv hz
  refine ⟨v,hd,_,⟨hw,(put_field hu c b q (z (pi/4))).trans ht,?_,he⟩,
    fun x hx => hw.certified.unique _ hx.1.certified.start hx.1.certified.evolves⟩
  rw [Function.comp_apply,put_potential]
  exact ho

end SeedCore.V5.Synthesis
