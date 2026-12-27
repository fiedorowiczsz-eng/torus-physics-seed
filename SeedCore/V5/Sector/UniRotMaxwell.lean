import SeedCore.V5.Sector.UniRotSymmetry
import SeedCore.V5.Sector.UniRotAlign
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

open SeedCore.V5.GaugeU SeedCore.V5.LockU SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {ι : Type} [Fintype ι]

open SeedCore.V5.B1Restrict (densityAligned currentAligned)

variable {u : SeedPair} (hu : normSq u = 1)

/-- The map used for the reduction is independent of the trajectories
    and of the values of the potentials. -/
def storeAt (d : Model Four) (w : State2 n) : World n Four :=
  rotate d (fun _ => hu) (storePair w)

theorem readAt_store (d : Model Four) (w : State2 n) :
    detector (storeAt hu d w) = join u w.1.2 w.1.1 :=
  rotated_detector d (fun _ => hu) ((w.1.2,w.1.1),w.2,1,0)

structure FrozenState (c : Couplings) (b : Mode) (q : ℝ) (u : SeedPair)
    (w : State2 n) (s : World n Four) : Prop where
  fixed : ∀ h : normSq u = 1, ∀ k, reflected (fun _ => h) (quartet c b q) k s = s
  links : s.1.1.1 = fun _ _ => 1
  higgs : s.1.1.2 = fun _ => fromSeed u
  momenta : s.2.1 = 0
  potential : s.1.2.1 = w.2.1
  electric : s.2.2 = w.2.2
  spin : detector s = join u w.1.2 w.1.1
  axes : ∀ i, densityAligned u (s.1.2.2 i) ∧ currentAligned u c.r
    (linksAt (quartet c b q) s.1 i) (s.1.2.2 i)
  gauss : Law (quartet c b q) s ↔ twoSpeciesGauss q w.1.1 w.1.2 w.2.2 = 0
  energy : Product.energy (quartet c b q) s =
    twoSpeciesTotalEnergy c.m c.r q w.1.1 w.1.2 w.2.1 w.2.2

theorem frozen_state (c : Couplings) (b : Mode) (q : ℝ) (hy : c.gY = 0)
    (hv : vacuum c) (w : State2 n) :
    FrozenState c b q u w (storeAt hu (quartet c b q) w) := by
  let d := quartet c b q
  have hf : Fixed (storePair w) := lock_fixed _ _ _ _ _ _
  obtain ⟨hl,hh,he,hp,ha,hv'⟩ :=
    rotated_bosons d (fun _ => hu) (storePair w) 1 0 rfl rfl rfl rfl
  refine ⟨fun h => (reflected_fixed (fun _ => h) d _).mpr hf,hl.trans (constant_links hu),
    hh.trans ?_,Prod.ext he (hp.trans ?_),ha,hv',readAt_store hu _ _,
    fun i => aligned_rotate hu d _ i (hf.densityAligned i) (hf.currentAligned c b q i),
    (GaugeU.law_iff d (axisGauge (n := n) (fun _ => hu)) 0 _).trans (Maxwell_law c b q w),
    (rotate_energy (fun _ => hu) d _).trans (frozen_exact_energy _ _ _ _ _ _ _ hy hv)⟩
  · funext x
    exact one_smul ℝ _
  · funext x
    exact zero_smul ℝ _

theorem exact_at (c : Couplings) (b : Mode) (q : ℝ) (hy : c.gY = 0)
    (hv : vacuum c) (r : ℝ → State2 n) :
    Motion (quartet c b q) (storeAt hu (quartet c b q) ∘ r) ↔ MaxwellPath c q r :=
  (rotated_motion (fun _ => hu) _ (storePair ∘ r)).trans (exact_Maxwell c b q hy hv r)

/-- Physical constant Higgs along any unit axis. The observer adds the
    two actual colour columns. The L5 path uses the A,E of the same state. -/
theorem arbitrary_axis (c : Couplings) (b : Mode) (q : ℝ) (hy : c.gY = 0)
    (hv : vacuum c) (w : State2 n) :
    let d := quartet c b q
    ∃! z : ℝ → World n Four, Certified d (storeAt hu d w) 0 z ∧
      embeddedJRMaxwell u c.m c.r 0 q (detector ∘ z)
        (fun t => (z t).1.2.1) (fun t => (z t).2.2) ∧
      ∃ r : ℝ → State2 n, r 0 = w ∧ MaxwellPath c q r ∧
        ∀ t, z t = storeAt hu d (r t) ∧ FrozenState c b q u (r t) (z t) := by
  let d := quartet c b q
  obtain ⟨r,⟨hi,hr⟩,_⟩ :=
    twoSpecies_global_well_posed c.m c.r q w.1.1 w.1.2 w.2.1 w.2.2
  have hc := Maxwell_certificate c b q hy hv (w := w) hi hr
  have hg := gauge_certified d (axisGauge (n := n) (fun _ => hu)) 0 hc
  let z := storeAt hu d ∘ r
  have hf (t : ℝ) : FrozenState c b q u (r t) (z t) := frozen_state hu c b q hy hv _
  refine ⟨z,⟨hg,?_,r,hi,hr,fun t => ⟨rfl,hf t⟩⟩,fun y h => hg.unique _ h.1.start h.1.evolves⟩
  have hd : detector ∘ z = fun t => join u (r t).1.2 (r t).1.1 := funext fun t => (hf t).spin
  rw [hd,show (fun t => (z t).1.2.1) = fun t => (r t).2.1 from funext fun t => (hf t).potential,
    show (fun t => (z t).2.2) = fun t => (r t).2.2 from funext fun t => (hf t).electric]
  exact (local_embedded_iff c b q (fun t => (r t).1.2) (fun t => (r t).1.1)
    (fun t => (r t).2.1) (fun t => (r t).2.2) hu hy hv).mp hc.local_eq

end SeedCore.V5.Product
