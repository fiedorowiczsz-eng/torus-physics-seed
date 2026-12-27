import SeedCore.V5.Witness.PullGridMotion
import SeedCore.V5.Witness.PullGridEnergy
import SeedCore.V5.Witness.SlabSignal
import SeedCore.V5.Witness.SlabShooting
import SeedCore.V5.YangMills.B1RestrictGauss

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

open SeedCore.V5.Slab SeedCore.V5.LightU

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-!
Read the physical branches directly from colour 0 in each of the two
fundamental flavours. P has charge −q and D has charge +q. Their equality
of densities is distinct from cancellation of the sum of colour currents.
-/

abbrev Duo (n : Fin 3 → ℕ) := World n (Fin 2)

def readP (s : Duo n) : DiracField n := fun x => s.1.2.2 0 x 0

def readD (s : Duo n) : DiracField n := fun x => s.1.2.2 1 x 0

def signal (s : Duo n) : ℝ := flux s.1.2.1 2 0 0

def signalRate (s : Duo n) : ℝ := -flux s.2.2 2 0 0

def curlJ (c : Couplings) (b : Mode) (q : ℝ) (s : Duo n) : ℝ :=
  flux (currentR (duo c b q) s.1) 2 0 0

def singletCurrent (c : Couplings) (b : Mode) (q : ℝ) (s : Duo n) : Prop :=
  ∀ (a : Fin 3) (x : Sites n) (K : Color),
    (∑ i, jrCurrent K.val c.r (linksAt (duo c b q) s.1 i) (s.1.2.2 i) a x) = 0

/-- All conclusions about the actual large-lattice path. The v4 Gauss
equation here has identically zero external density. -/
structure ExactPair (c : Couplings) (b : Mode) (q : ℝ) (k : ℕ)
    (s : Duo n) (z : ℝ → Duo n) : Prop where
  certified : Certified (duo c b q) s 0 z
  law : ∀ t, Law (duo c b q) (z t)
  vacuum : ∀ t, (z t).1.1.1 = (fun _ _ => 1) ∧ (z t).2.1 = 0 ∧
    (z t).1.1.2 = (fun _ => fromSeed pole)
  neutral : ∀ t x, diracDensity (readP (z t) x) = diracDensity (readD (z t) x)
  chargeless : ∀ t i x, charge ((z t).1.2.2 i x) = 0
  cancellation : ∀ t, singletCurrent c b q (z t)
  current : ∀ t a x, currentR (duo c b q) (z t).1 a x =
    q * twoSpeciesCurrent c.r q (z t).1.2.1 (readD (z t)) (readP (z t)) a x
  divergence_zero : ∀ t x, divergence (z t).2.2 x = 0
  gauss_v4 : ∀ t x, twoSpeciesGauss q (readD (z t)) (readP (z t)) (z t).2.2 x = 0
  v4 : DiracMaxwellTwoSpecies c.m c.r q (readD ∘ z) (readP ∘ z)
    (fun t => (z t).1.2.1) (fun t => (z t).2.2)
  energy_v4 : ∀ t, energy (duo c b q) (z t) =
    twoSpeciesTotalEnergy c.m c.r q (readD (z t)) (readP (z t)) (z t).1.2.1 (z t).2.2
  populations : ∀ t, (∑ x, diracDensity (readP (z t) x)) = k ∧
    (∑ x, diracDensity (readD (z t) x)) = k
  total : ∀ t, particles (duo c b q) (z t) = 2 * k
  present : ∀ t, readP (z t) ≠ 0 ∧ readD (z t) ≠ 0

namespace Cover

variable (p : Cover n twoSites)

def slab (w : Variables) : Duo n := p.world (atRest w)

theorem readP_slab (w : Variables) : readP (p.slab w) = p.node (Slab.up w.1) := by
  funext x
  simp [readP, slab, world, config, node, atRest, members, colours, both_eval, Slab.up]

theorem readD_slab (w : Variables) : readD (p.slab w) = p.node (Slab.up (Slab.flip w.1)) := by
  funext x
  simp [readD, slab, world, config, node, atRest, members, colours, both_eval, Slab.up]

theorem neutral_slab (w : Variables) (x : Sites n) :
    diracDensity (readP (p.slab w) x) = diracDensity (readD (p.slab w) x) := by
  rw [p.readP_slab, p.readD_slab]
  exact (scalar_density (w.1 (p.site x))).2.symm

theorem divergence_slab (w : Variables) (x : Sites n) : divergence (p.slab w).2.2 x = 0 :=
  (p.divergence_site (sheet w.2.2) x).trans (sheet_div _ _)

theorem twoGauss_slab (q : ℝ) (w : Variables) (x : Sites n) :
    twoSpeciesGauss q (readD (p.slab w)) (readP (p.slab w)) (p.slab w).2.2 x = 0 := by
  rw [twoSpeciesGauss, p.divergence_slab, p.neutral_slab, sub_self, mul_zero, sub_zero]

theorem cancel_slab (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) :
    singletCurrent c b q (p.slab w) := by
  intro a x K
  simp only [slab, world, p.linksAt_edge]
  simp only [config, p.jrCurrent_site, Fin.sum_univ_two]
  rw [(phases c b q w).1, (phases c b q w).2]
  exact cancel_current c.r q w.2.1 w.1 K a (p.site x)

theorem current_slab (c : Couplings) (b : Mode) (q : ℝ) (w : Variables)
    (a : Fin 3) (x : Sites n) :
    currentR (duo c b q) (p.slab w).1 a x =
      q * twoSpeciesCurrent c.r q (p.slab w).1.2.1 (readD (p.slab w)) (readP (p.slab w)) a x := by
  rw [p.readP_slab, p.readD_slab]
  exact (p.currentR_site (duo c b q) (atRest w).1 a x).trans ((net_current c b q w a (p.site x)).trans
    (congrArg (fun z : ℝ => q * z) (p.twoCurrent_site c.r q (sheet w.2.1)
      (Slab.up (Slab.flip w.1)) (Slab.up w.1) a x).symm))

theorem energy_slab (c : Couplings) (b : Mode) (q : ℝ) (w : Variables)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    energy (duo c b q) (p.slab w) =
      twoSpeciesTotalEnergy c.m c.r q (readD (p.slab w)) (readP (p.slab w))
        (p.slab w).1.2.1 (p.slab w).2.2 := by
  rw [p.readP_slab, p.readD_slab, slab, p.energy_world, massive_energy _ _ _ _ hy hv]
  exact (p.twoEnergy_pull c.m c.r q (Slab.up (Slab.flip w.1)) (Slab.up w.1)
    (sheet w.2.1) (sheet w.2.2)).symm

theorem population_slab (X : DiracField twoSites) (hx : (∑ y, diracDensity (X y)) = 1) :
    (∑ x, diracDensity (p.node X x)) = p.degree := by
  have he := p.sum (fun y => diracDensity (X y))
  rw [hx, mul_one] at he
  exact he

theorem nonzero_slab (X : DiracField twoSites) (hx : (∑ y, diracDensity (X y)) = 1) :
    p.node X ≠ 0 := by
  intro h
  have he : X = 0 := p.node_injective (h.trans p.node_zero.symm)
  simp [he, diracDensity, normSq] at hx


/-- The equilibrium condition constrains the Higgs potential alone. The
mass and the Wilson coefficient are arbitrary real parameters. -/
theorem exact_slab (c : Couplings) (b : Mode) (q : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1)
    {w : ℝ → Variables} (hw : Dynamics c.m c.r q w)
    (hn : (∑ y, diracDensity (Slab.up (w 0).1 y)) = 1) :
    ExactPair c b q p.degree (p.slab (w 0)) (p.slab ∘ w) := by
  have hh (t : ℝ) :
      (∑ y, diracDensity (Slab.up (w t).1 y)) = 1 ∧
      (∑ y, diracDensity (Slab.up (Slab.flip (w t).1) y)) = 1 :=
    ⟨(massive_norms hw t).1.trans hn, (massive_norms hw t).2.trans hn⟩
  have hb : Certified (duo c b q) (atRest (w 0)) 0 (fun t => atRest (w t)) :=
    certify rfl (full_motion c b q hy hv hw) (fun _ => legal _)
  refine ⟨p.certified hb, fun t => (p.law_iff _ _).mpr (exact_law c b q (w t)),
    fun _ => ⟨rfl, rfl, rfl⟩, fun t => p.neutral_slab (w t), ?_,
    fun t => p.cancel_slab c b q (w t), fun t => p.current_slab c b q (w t),
    fun t => p.divergence_slab (w t), fun t => p.twoGauss_slab q (w t), ?_,
    fun t => p.energy_slab c b q (w t) hy hv, ?_, ?_, ?_⟩
  · intro t i x
    exact no_colour_density (members (w t).1 i (p.site x))
  · simp only [Function.comp_def, p.readD_slab, p.readP_slab]
    exact (p.twoSpecies_iff c.m c.r q (fun t => Slab.up (Slab.flip (w t).1))
      (fun t => Slab.up (w t).1) (fun t => sheet (w t).2.1) (fun t => sheet (w t).2.2)).mpr
      (two_species hw)
  · intro t
    rw [Function.comp_apply, p.readP_slab, p.readD_slab]
    exact ⟨p.population_slab _ (hh t).1, p.population_slab _ (hh t).2⟩
  · intro t
    rw [Function.comp_apply, slab, p.particles_world, massive_particles, (hh t).1]
    ring
  · intro t
    rw [Function.comp_apply, p.readP_slab, p.readD_slab]
    exact ⟨p.nonzero_slab _ (hh t).1, p.nonzero_slab _ (hh t).2⟩

end Cover


namespace ExactPair

variable {c : Couplings} {b : Mode} {q : ℝ} {k : ℕ} {s : Duo n} {z : ℝ → Duo n}

/-- The v4 embedded formulation is available for any constant normalized
frame, with no background inserted into the additive Gauss constraint. -/
theorem embedded (h : ExactPair c b q k s z) {u : SeedPair} (hu : normSq u = 1) :
    embeddedJRMaxwell u c.m c.r 0 q (fun t => join u (readP (z t)) (readD (z t)))
      (fun t => (z t).1.2.1) (fun t => (z t).2.2) :=
  (embeddedJRMaxwell_iff_twoSpecies hu c.m c.r q _ _ _ _).mpr h.v4

theorem zero_background (h : ExactPair c b q k s z) {u : SeedPair}
    (hu : normSq u = 1) (t : ℝ) :
    jrGauss u q 0 (join u (readP (z t)) (readD (z t)), (z t).1.2.1, (z t).2.2) = 0 := by
  funext x
  simp only [jrGauss, join, jrChargeDensity_mix hu, Pi.zero_apply, h.neutral t x,
    h.divergence_zero t x, sub_self, mul_zero]

theorem density_aligned (h : ExactPair c b q k s z) (t : ℝ) (i : Fin 2) (u : SeedPair) :
    SeedCore.V5.B1Restrict.densityAligned u ((z t).1.2.2 i) := by
  intro x K hK
  have he (A : Color) : SeedCore.V5.B1Restrict.colourDensity A.val ((z t).1.2.2 i x) = 0 := by
    have hg := charge_pair ((z t).1.2.2 i x) A
    rw [h.chargeless] at hg
    simpa [SeedCore.V5.B1Restrict.colourDensity, trPair] using hg.symm
  exact (he ⟨K,hK⟩).trans (by rw [show
    SeedCore.V5.B1Restrict.colourDensity (blochHiggs u) ((z t).1.2.2 i x) = 0 from
      he (fromSeed u), mul_zero])

end ExactPair

end SeedCore.V5.PullGrid
