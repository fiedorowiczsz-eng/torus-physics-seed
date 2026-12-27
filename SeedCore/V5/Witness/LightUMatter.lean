import SeedCore.V5.Witness.LightUGrid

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
Colour 0 is left-handed and colour 1 right-handed. The two spins of
each flavour have the same eigenvalue of diag(σ₃,−σ₃). The map to
the two charged species reads two actual components of the state.
-/

def model (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) := duo (zeroMass l hl) b q

def amp (θ : Plane) (x : Site) : ℂ := if x = 0 then rot (θ x) else 0

def spin (i : Fin 2) (z : ℂ) : IsoSpinor :=
  ![(if i = 0 then (z, 0) else (0, z), 0), (0, if i = 0 then (0, z) else (z, 0))]

def matter (θ : Plane) (i : Fin 2) : DoubletField twoSites :=
  fun x => spin i (amp θ x)

abbrev Full := World twoSites (Fin 2)

def lift (s : Reduced) : Full :=
  (((fun _ _ => 1, fun _ => fromSeed pole), potential s, matter s.1),
    (0, 0), electric s)

def readP (w : Full) : DiracField twoSites := fun x => w.1.2.2 0 x 0
def readD (w : Full) : DiracField twoSites := fun x => w.1.2.2 1 x 1

theorem readP_eq (s : Reduced) (x : Site) : readP (lift s) x = ((amp s.1 x, 0), 0) := by
  simp [readP, lift, matter, spin]

theorem readD_eq (s : Reduced) (x : Site) : readD (lift s) x = (0, (amp s.1 x, 0)) := by
  simp [readD, lift, matter, spin]

theorem split (s : Reduced) : PairN.Split (readP (lift s)) (readD (lift s)) :=
  ⟨fun x => by simp only [readP_eq], fun x => by simp only [readD_eq]⟩

theorem initP (a : Plane) : readP (lift (initial a)) = PairN.layerP := by
  funext x
  by_cases hx : x = 0 <;>
    simp [readP_eq, initial, PairN.layerP, PairN.layer, layer_iff, amp, rot, pole, hx]

theorem initD (a : Plane) : readD (lift (initial a)) = PairN.layerD := by
  funext x
  by_cases hx : x = 0 <;>
    simp [readD_eq, initial, PairN.layerD, PairN.layer, layer_iff, amp, rot, pole, hx]

theorem amp_sq (θ : Plane) (x : Site) : ‖amp θ x‖ ^ 2 = occupied x := by
  by_cases hx : x = 0 <;> simp [amp, occupied, hx, rot_norm_sq_eq_one]

theorem amp_product (θ : Plane) (x : Site) :
    star (amp θ x) * amp θ x = (occupied x : ℂ) := by
  by_cases hx : x = 0
  · rw [amp, ite_eq_left hx, occupied, ite_eq_left hx, Complex.ofReal_one]
    exact rot_star_mul_self _
  · simp [amp, occupied, hx]

theorem densityP (s : Reduced) (x : Site) : diracDensity (readP (lift s) x) = occupied x := by
  simp [readP_eq, diracDensity, normSq, amp_sq]

theorem densityD (s : Reduced) (x : Site) : diracDensity (readD (lift s) x) = occupied x := by
  simp [readD_eq, diracDensity, normSq, amp_sq]

theorem nonzero (s : Reduced) : readP (lift s) ≠ 0 ∧ readD (lift s) ≠ 0 := by
  constructor
  · intro h
    have e := densityP s 0
    simp [h, diracDensity, normSq, occupied] at e
  · intro h
    have e := densityD s 0
    simp [h, diracDensity, normSq, occupied] at e

theorem spin_density (θ : Plane) (i : Fin 2) (x : Site) :
    jrDensity (matter θ i x) = 2 * occupied x := by
  fin_cases i <;>
    simp [matter, spin, jrDensity, Fin.sum_univ_two, diracDensity, normSq, amp_sq, two_mul]

theorem particle_count (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) (s : Reduced) :
    particles (model l hl b q) (lift s) = 2 := by
  simp only [particles, lift, model, duo, number, spin_density, ← Finset.mul_sum,
    occupied_sum, Fin.sum_univ_two]
  norm_num

theorem lift_valid (s : Reduced) : valid (lift s) := by
  intro k x
  simp [lift, IsSU2Mat]

/-- The colour density has no component along any traceless generator.
The identity with a general complex matrix is stronger than its real part. -/
theorem spin_trace (M : Mat2) (i : Fin 2) (z w : ℂ) :
    jrInner (spin i z) (isoActSpinor M (spin i w)) = trace M * (star z * w) := by
  fin_cases i <;>
    simp [spin, jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply,
      trace_fin_two] <;> ring

theorem spin_charge (i : Fin 2) (z : ℂ) : charge (spin i z) = 0 := by
  apply color_ext
  intro K
  rw [charge_pair, spin_trace, traceless]
  simp [trPair]

theorem lift_law (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) (s : Reduced) :
    Law (model l hl b q) (lift s) := by
  constructor
  · intro x
    simp [gaussSU, covDivE, lift, bracket, matter, spin_charge]
  · intro x
    simp [gaussR, lift, electric, sheet_div, spin_density, model, duo, pol, Fin.sum_univ_two]

end SeedCore.V5.LightU
