import SeedCore.V5.Sector.UniLocked
import SeedCore.V5.Sector.RadialUFrozen
import SeedCore.V5.Unification.UniFrozen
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

open SeedCore.V5.LockU SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (densityAligned currentAligned)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Use v4 order (+q,-q) in State2, but (P,D) in join. -/
def storePair (w : State2 n) := frozen w.1.2 w.1.1 w.2.1 w.2.2
def readPair (s : World n Four) : State2 n :=
  ((readD s.1.2.2,readP s.1.2.2),s.1.2.1,s.2.2)

omit [∀ a, NeZero (n a)] in
theorem read_store (w : State2 n) : readPair (storePair w) = w := rfl

omit [∀ a, NeZero (n a)] in
theorem stored_valid (w : State2 n) : valid (storePair w) :=
  lock_physical ((w.1.2,w.1.1),w.2,1,0)

def MaxwellPath (c : Couplings) (q : ℝ) (r : ℝ → State2 n) :=
  DiracMaxwellTwoSpecies c.m c.r q (fun t => (r t).1.1)
    (fun t => (r t).1.2) (fun t => (r t).2.1) (fun t => (r t).2.2)

theorem exact_Maxwell (c : Couplings) (b : Mode) (q : ℝ) (hy : c.gY = 0)
    (hv : vacuum c) (r : ℝ → State2 n) :
    Motion (quartet c b q) (storePair ∘ r) ↔ MaxwellPath c q r := by
  rw [← local_equations]
  exact local_twoSpecies_iff c b q (fun t => (r t).1.2) (fun t => (r t).1.1)
    (fun t => (r t).2.1) (fun t => (r t).2.2) hy hv

theorem Maxwell_certificate (c : Couplings) (b : Mode) (q : ℝ) (hy : c.gY = 0)
    (hv : vacuum c) {w : State2 n} {r : ℝ → State2 n}
    (hi : r 0 = w) (hm : MaxwellPath c q r) :
    Certified (quartet c b q) (storePair w) 0 (storePair ∘ r) :=
  certify (congrArg storePair hi) ((exact_Maxwell c b q hy hv r).mpr hm)
    (fun t => stored_valid (r t))

theorem Maxwell_law (c : Couplings) (b : Mode) (q : ℝ) (w : State2 n) :
    Law (quartet c b q) (storePair w) ↔ twoSpeciesGauss q w.1.1 w.1.2 w.2.2 = 0 :=
  law_lock_iff c b q w.1.2 w.1.1 w.2.1 w.2.2 1 0

theorem Maxwell_evolution (c : Couplings) (b : Mode) (q : ℝ) (hy : c.gY = 0) (hv : vacuum c)
    {w : State2 n} {z : ℝ → World n Four} (hs : z 0 = storePair w)
    (hz : Motion (quartet c b q) z) :
    storePair ∘ readPair ∘ z = z ∧ MaxwellPath c q (readPair ∘ z) := by
  obtain ⟨r,⟨hi,hr⟩,_⟩ :=
    twoSpecies_global_well_posed c.m c.r q w.1.1 w.1.2 w.2.1 w.2.2
  have he := (Maxwell_certificate c b q hy hv (w := w) hi hr).unique z hs hz
  subst z
  exact ⟨rfl,hr⟩

/-- All conclusions use only t = 0. No condition on A, no hypothesis
on current or density at any positive or negative time. -/
theorem frozen_evolution (c : Couplings) (b : Mode) (q : ℝ) (hy : c.gY = 0) (hv : vacuum c)
    (w : State2 n) :
    ∃! z : ℝ → World n Four, z 0 = storePair w ∧ Motion (quartet c b q) z ∧
      Certified (quartet c b q) (storePair w) 0 z ∧
      MaxwellPath c q (readPair ∘ z) ∧
      (∀ u, normSq u = 1 → embeddedJRMaxwell u c.m c.r 0 q
        (fun t => join u (readP (z t).1.2.2) (readD (z t).1.2.2))
        (fun t => (z t).1.2.1) (fun t => (z t).2.2)) ∧
      ∀ t, z t = storePair (readPair (z t)) ∧ Fixed (z t) ∧
        (z t).1.1.1 = (fun _ _ => 1) ∧ (z t).1.1.2 = (fun _ => fromSeed pole) ∧
        (z t).2.1 = 0 ∧
        (∀ i, densityAligned pole ((z t).1.2.2 i) ∧ currentAligned pole c.r
          (linksAt (quartet c b q) (z t).1 i) ((z t).1.2.2 i)) ∧
        (Law (quartet c b q) (z t) ↔ twoSpeciesGauss q w.1.1 w.1.2 w.2.2 = 0) ∧
        energy (quartet c b q) (z t) = twoSpeciesTotalEnergy c.m c.r q
          (readD (z t).1.2.2) (readP (z t).1.2.2) (z t).1.2.1 (z t).2.2 := by
  obtain ⟨r,⟨hi,hr⟩,_⟩ :=
    twoSpecies_global_well_posed c.m c.r q w.1.1 w.1.2 w.2.1 w.2.2
  have hc := Maxwell_certificate c b q hy hv (w := w) hi hr
  refine ⟨storePair ∘ r,⟨hc.start,hc.evolves,hc,hr,?_,?_⟩,
    fun y h => hc.unique y h.1 h.2.1⟩
  · intro u ht
    exact (local_embedded_iff c b q (fun t => (r t).1.2) (fun t => (r t).1.1)
      (fun t => (r t).2.1) (fun t => (r t).2.2) ht hy hv).mp hc.local_eq
  · intro t
    have hf : Fixed (storePair (r t)) := lock_fixed _ _ _ _ _ _
    refine ⟨rfl,hf,rfl,?_,?_,fun i => ⟨hf.densityAligned i,hf.currentAligned c b q i⟩,
      (hc.propagate t).trans (Maxwell_law c b q w),
      frozen_exact_energy _ _ _ _ _ _ _ hy hv⟩
    · funext x
      simp [storePair,frozen,lock,radialField]
    · refine Prod.ext rfl ?_
      funext x
      simp [storePair,frozen,lock,radialField]

end SeedCore.V5.Product
