import SeedCore.V5.Witness.LightULocal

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
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LightU

/-!
Readout maps on the full product world and a single certificate for
both theories. The L5 uniqueness quantifier is over unrestricted L5
solutions, even when they are not given by the reduced ansatz.
-/

abbrev Path := ℝ → Full
def P (z : Path) (t : ℝ) := readP (z t)
def D (z : Path) (t : ℝ) := readD (z t)
def A (z : Path) (t : ℝ) := (z t).1.2.1
def E (z : Path) (t : ℝ) := (z t).2.2
def B (z : Path) (t : ℝ) := flux (A z t) 2 0 0
def V (z : Path) (t : ℝ) := -flux (E z t) 2 0 0
abbrev path (s : ℝ → Reduced) : Path := fun t => lift (s t)

theorem Orbit.solution {s : ℝ → Reduced} {q : ℝ} (h : Orbit q s)
    {a : Plane} (hs : s 0 = initial a) :
    PairN.Solution pole q (sheet a) (P (path s)) (D (path s)) (A (path s)) (E (path s)) := by
  let z := path s
  let W : ℝ → JRState twoSites := fun t => (PairN.paired pole (P z) (D z) t, A z t, E z t)
  have hp : P z 0 = PairN.layerP := by
    change readP (lift (s 0)) = _
    rw [hs, initP]
  have hd : D z 0 = PairN.layerD := by
    change readD (lift (s 0)) = _
    rw [hs, initD]
  have ha : A z 0 = sheet a := congrArg potential hs
  have he : E z 0 = 0 := by
    change electric (s 0) = _
    rw [hs]
    exact sheet_zero
  have hw : W 0 = PairN.start pole (sheet a) := by
    change (join pole (P z 0) (D z 0), A z 0, E z 0) =
      (join pole PairN.layerP PairN.layerD, sheet a, 0)
    rw [hp, hd, ha, he]
  have hj (t : ℝ) (x : Site) :
      jrChargeDensity pole q (PairN.paired pole (P z) (D z) t x) = 0 := by
    change jrChargeDensity pole q (mix pole (readP (lift (s t)) x) (readD (lift (s t)) x)) = _
    rw [jrChargeDensity_mix pole_unit, densityP, densityD, sub_self, mul_zero]
  refine ⟨hp, hd, ha, he, h.embedded, h.two, ?_, fun t => split (s t), ?_, ?_,
    fun t => nonzero (s t), ?_, ?_, ?_, ?_⟩
  · intro w hw₀ hwd
    change w = W
    exact (embeddedJRMaxwell_global pole_unit 0 0 0 q (PairN.start pole (sheet a))).unique
      ⟨hw₀, hwd⟩ ⟨hw, h.embedded⟩
  · intro t
    funext x
    change divergence (electric (s t)) x -
      (jrChargeDensity pole q (PairN.paired pole (P z) (D z) t x) - q * (0 : ℝ)) = 0
    rw [hj, electric, sheet_div]
    ring
  · intro t
    exact Finset.sum_eq_zero fun x _ => hj t x
  · intro t
    simp only [P, D, path, densityP, densityD, occupied_sum, layer_size, and_self]
  · intro t
    simp only [jrTotalNorm, PairN.paired, join, jrDensity_mix pole_unit, P, D, path,
      densityP, densityD, Finset.sum_add_distrib, occupied_sum, layer_size]
    norm_num
  · rw [layer_size]
    norm_num
  · intro t
    rw [← hw]
    exact jrCoupledEnergy_conserved pole_unit h.embedded t 0

/-- Conditions visible directly on a single full state. -/
def Frozen (w : Full) : Prop :=
  (∀ k x, w.1.1.1 k x = 1) ∧ (∀ x, w.1.1.2 x = fromSeed pole) ∧
  w.2.1.1 = 0 ∧ w.2.1.2 = 0 ∧
  (∀ i x, (w.1.2.2 i x 0).2 = 0 ∧ (w.1.2.2 i x 1).1 = 0) ∧
  (∀ i x, charge (w.1.2.2 i x) = 0)

theorem lift_frozen (r : Reduced) : Frozen (lift r) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, rfl, rfl, ?_, fun i x => spin_charge i (amp r.1 x)⟩
  intro i x
  simp [lift, matter, spin]

structure Witness (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) (a : Plane) (z : Path) : Prop where
  start : z 0 = lift (initial a)
  equations : LocalSystem (model l hl b q) z
  physical : ∀ t, valid (z t)
  frozen : ∀ t, Frozen (z t)
  gauss : ∀ t, Law (model l hl b q) (z t)
  count : ∀ t, particles (model l hl b q) (z t) = 2
  solution : PairN.Solution pole q (sheet a) (P z) (D z) (A z) (E z)
  current : ∀ t, currentR (model l hl b q) (z t).1 =
    jrChargeCurrent pole 0 q (embed pole q (A z t)) (PairN.paired pole (P z) (D z) t)
  slice : ∀ t, ∃ r : Reduced, z t = lift r

theorem Orbit.witness {s : ℝ → Reduced} {q : ℝ} (h : Orbit q s)
    {a : Plane} (hs : s 0 = initial a) (l : ℝ) (hl : 0 ≤ l) (b : Mode) :
    Witness l hl b q a (path s) := by
  refine ⟨congrArg lift hs, h.local_system l hl b, fun t => lift_valid (s t),
    fun t => lift_frozen (s t), fun t => lift_law l hl b q (s t),
    fun t => particle_count l hl b q (s t), h.solution hs, ?_, fun t => ⟨s t, rfl⟩⟩
  intro t
  change _ = jrChargeCurrent pole 0 q (embed pole q (potential (s t)))
    (join pole (readP (lift (s t))) (readD (lift (s t))))
  rw [jrCharge_twoSpecies pole_unit]
  exact current_pair l hl b q (s t)

/-- The local densities coincide even before summing over the torus. -/
theorem Witness.pointwise {l : ℝ} {hl : 0 ≤ l} {b : Mode} {q : ℝ} {a : Plane} {z : Path}
    (h : Witness l hl b q a z) (t : ℝ) (x : Site) :
    diracDensity (P z t x) = occupied x ∧ diracDensity (D z t x) = occupied x ∧
    (P z t x).1 = (D z t x).2 ∧ divergence (E z t) x = 0 ∧
    jrChargeDensity pole q (PairN.paired pole (P z) (D z) t x) = 0 := by
  obtain ⟨r,hr⟩ := h.slice t
  simp only [PairN.paired, join, jrChargeDensity_mix pole_unit, P, D, E, hr]
  refine ⟨densityP r x, densityD r x, ?_, sheet_div r.2.2 x, ?_⟩
  · rw [readP_eq, readD_eq]
  · rw [densityP, densityD, sub_self, mul_zero]

/-- Every colour-current test vanishes for each flavour separately. -/
theorem Witness.colour_current {l : ℝ} {hl : 0 ≤ l} {b : Mode} {q : ℝ} {a : Plane} {z : Path}
    (h : Witness l hl b q a z) (t : ℝ) (i : Fin 2) (k : Fin 3) (x : Site) (K : Color) :
    jrCurrent K.val 0 (linksAt (model l hl b q) (z t).1 i) ((z t).1.2.2 i) k x = 0 := by
  obtain ⟨r,hr⟩ := h.slice t
  rw [hr]
  exact colour_zero (-pol i * q) (potential r) (amp r.1) i k x K

/-- The same path works for either choice of Yukawa operator and all λ ≥ 0. -/
theorem arbitrary_initial (q : ℝ) (a : Plane) :
    ∃ z : Path, ∀ (l : ℝ) (hl : 0 ≤ l) (b : Mode), Witness l hl b q a z := by
  obtain ⟨s, ⟨hs, h⟩, _⟩ := orbit_global q (initial a)
  exact ⟨path s, h.witness hs⟩

end SeedCore.V5.LightU
