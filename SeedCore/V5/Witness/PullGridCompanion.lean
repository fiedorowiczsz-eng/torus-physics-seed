import SeedCore.V5.Witness.PullGridProbe
import SeedCore.V5.Witness.PullGridRadial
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
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

open SeedCore.V5.RadialU
open SeedCore.V5.B1Restrict (currentAligned densityAligned colourDensity scalarBalanced
  scalarResidual)

variable {n l : Fin 3 → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (l a)]

/-- Use the two actual colour-0 readouts as the input to the locked
four-flavour construction, without changing either Maxwell array. -/
def companion (s : Duo n) : World n Four :=
  frozen (readP s) (readD s) s.1.2.1 s.2.2

theorem Cover.companion_world (p : Cover n l) (s : Duo l) :
    companion (p.world s) = p.world (companion s) := rfl

theorem axis_pair (K : Color) :
    SeedCore.V5.B1Restrict.axis pole K.val = trPair (fromSeed pole).val K.val :=
  trPair_comm K.val (fromSeed pole).val

theorem copy_aligned (r e : ℝ) (A : LinkArray n) (j : Fin 2) (P : DiracField n) :
    densityAligned pole (copyField j P) ∧
    currentAligned pole r (parallelLink e (fun _ _ => 1) A) (copyField j P) := by
  constructor
  · intro x K hK
    have hc (L : Color) : colourDensity L.val (copyField j P x) =
        pol j * trPair (fromSeed pole).val L.val * diracDensity (P x) :=
      neg_injective ((charge_pair _ L).symm.trans (charge_copy j (P x) L))
    change colourDensity (⟨K,hK⟩ : Color).val _ = SeedCore.V5.B1Restrict.axis pole
      (⟨K,hK⟩ : Color).val * colourDensity (fromSeed pole).val _
    rw [hc, hc, axis_pair, pole_pair]
    ring
  · intro a x K hK
    change jrCurrent (⟨K,hK⟩ : Color).val r _ _ a x = SeedCore.V5.B1Restrict.axis pole
      (⟨K,hK⟩ : Color).val * jrCurrent (fromSeed pole).val r _ _ a x
    rw [colour_current_copy, colour_current_copy, axis_pair, pole_pair]
    ring

theorem companion_aligned (c : Couplings) (b : Mode) (q : ℝ) (s : Duo n) (i : Four) :
    densityAligned pole ((companion s).1.2.2 i) ∧
    currentAligned pole c.r (linksAt (quartet c b q) (companion s).1 i)
      ((companion s).1.2.2 i) := by
  rcases i with ⟨i,j⟩
  fin_cases i
  · simp only [companion, frozen, lock, linksAt]
    exact copy_aligned _ _ _ _ _
  · simp only [companion, frozen, lock, linksAt]
    exact copy_aligned _ _ _ _ _

/-- All Maxwell observables coincide on the two paths. The quartet also
has individual alignment in each irreducible flavour. -/
structure CompanionPair (c : Couplings) (b : Mode) (q : ℝ) (s : Duo n)
    (z : ℝ → Duo n) : Prop where
  certified : Certified (quartet c b q) (companion s) 0 (companion ∘ z)
  law : ∀ t, Law (quartet c b q) (companion (z t))
  aligned : ∀ t i, densityAligned pole ((companion (z t)).1.2.2 i) ∧
    currentAligned pole c.r (linksAt (quartet c b q) (companion (z t)).1 i)
      ((companion (z t)).1.2.2 i)
  balanced : ∀ t i, scalarBalanced pole c.lam c.v c.gY ((companion (z t)).1.2.2 i)
  current : ∀ t, currentR (quartet c b q) (companion (z t)).1 = currentR (duo c b q) (z t).1
  energy : ∀ t, Product.energy (quartet c b q) (companion (z t)) = Product.energy (duo c b q) (z t)
  number : ∀ t, particles (quartet c b q) (companion (z t)) = particles (duo c b q) (z t)
  field : ∀ t, (companion (z t)).1.2.1 = (z t).1.2.1 ∧ (companion (z t)).2.2 = (z t).2.2

theorem ExactPair.companion_pair {c : Couplings} {b : Mode} {q : ℝ} {k : ℕ}
    {s : Duo n} {z : ℝ → Duo n} (h : ExactPair c b q k s z)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) : CompanionPair c b q s z := by
  have hl : LocalSystem (quartet c b q) (companion ∘ z) :=
    (local_twoSpecies_iff c b q (readP ∘ z) (readD ∘ z) (fun t => (z t).1.2.1)
      (fun t => (z t).2.2) hy hv).mpr h.v4
  have hc : Certified (quartet c b q) (companion s) 0 (companion ∘ z) :=
    certify (congrArg companion h.certified.start) ((local_equations _ _).mp hl)
      (fun _ => lock_valid _ _ _ _ _ _)
  refine ⟨hc, ?_, fun _ => companion_aligned _ _ _ _, ?_, ?_, ?_, ?_, fun _ => ⟨rfl,rfl⟩⟩
  · intro t
    exact (law_lock_iff c b q (readP (z t)) (readD (z t)) (z t).1.2.1 (z t).2.2 1 0).mpr
      (funext (h.gauss_v4 t))
  · intro t i x K _
    rcases hv with hv|hv <;> simp [scalarResidual, hy, hv]
  · intro t
    funext a x
    exact (currentR_lock c b q (readP (z t)) (readD (z t)) (z t).1.2.1 (z t).2.2
      1 0 a x).trans (h.current t a x).symm
  · intro t
    rw [companion, frozen_exact_energy _ _ _ _ _ _ _ hy hv, h.energy_v4]
  · intro t
    rw [companion, frozen, lock_particles, (h.populations t).1, (h.populations t).2, h.total]
    ring

theorem Launch.companion_pair {h : Even (n 0)} {c : Couplings} {b : Mode} {q v : ℝ}
    {z : ℝ → Duo n} (hz : Launch h c b q v z) (hy : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v^2 = 1) : CompanionPair c b q (start h v) z :=
  hz.pair.companion_pair hy hv


/-- Packaging in the order expected by the v4 global uniqueness theorem. -/
def readV4 (s : Duo n) : State2 n := ((readD s, readP s), s.1.2.1, s.2.2)

theorem ExactPair.unique_v4 {c : Couplings} {b : Mode} {q : ℝ} {k : ℕ}
    {s : Duo n} {z : ℝ → Duo n} (h : ExactPair c b q k s z) (u : ℝ → State2 n)
    (hu : u 0 = readV4 s)
    (hm : DiracMaxwellTwoSpecies c.m c.r q (fun t => (u t).1.1) (fun t => (u t).1.2)
      (fun t => (u t).2.1) (fun t => (u t).2.2)) :
    u = readV4 ∘ z :=
  (twoSpecies_global_well_posed c.m c.r q (readD s) (readP s) s.1.2.1 s.2.2).unique
    ⟨hu, hm⟩ ⟨congrArg readV4 h.certified.start, h.v4⟩

end SeedCore.V5.PullGrid
