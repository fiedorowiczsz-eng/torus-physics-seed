import SeedCore.V5.Unification.UniData
import SeedCore.V5.Unification.UniFlavour
import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.Witness.PairNData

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
On the two-site torus every link in direction 2 is a loop. The labels of
the two layers are the sites themselves. Only one of them carries matter.
-/

abbrev Site := Sites twoSites
abbrev Plane := Site → ℝ
abbrev Reduced := Plane × Plane × Plane

theorem side_sizes : twoSites 0 = 2 ∧ twoSites 1 = 1 ∧ twoSites 2 = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem after_one (x : Site) : after 1 x = x := by
  have h : (1 : Fin (twoSites 1)) = 0 := by decide
  rw [after, h, add_zero, Function.update_eq_self]

theorem after_two (x : Site) : after 2 x = x := by
  have h : (1 : Fin (twoSites 2)) = 0 := by decide
  rw [after, h, add_zero, Function.update_eq_self]

theorem layer_iff (x : Site) : x 0 = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  funext k
  fin_cases k
  · exact h
  · exact Subsingleton.elim (α := Fin 1) (x 1 : Fin 1) 0
  · exact Subsingleton.elim (α := Fin 1) (x 2 : Fin 1) 0

theorem shifted_ne : after 0 (0 : Site) ≠ 0 := by
  intro h
  have hn : (1 : Fin (twoSites 0)) ≠ 0 := by decide
  apply hn
  simpa [after] using congrFun h 0

def occupied (x : Site) : ℝ := if x = 0 then 1 else 0

theorem occupied_sum : ∑ x, occupied x = 1 := by simp [occupied]

theorem layer_size : PairN.layerSize twoSites = 1 := by
  simpa only [PairN.layerSize, layer_iff, occupied] using occupied_sum

/-- A real link array along the short third axis, with no restriction on
its two values. In particular it need not have zero mean. -/
def sheet (a : Plane) : LinkArray twoSites := fun k x => if k = 2 then a x else 0

theorem sheet_zero : sheet 0 = 0 := by funext k x; simp [sheet]

theorem sheet_div (e : Plane) (x : Site) : divergence (sheet e) x = 0 := by
  simp [divergence, diff, sheet, twoSites_before, after_two]

theorem sheet_flux (a : Plane) (x : Site) :
    flux (sheet a) 2 0 x = a x - a (after 0 x) := by
  simp [flux, sheet]

theorem sheet_magnetic (a : Plane) :
    magnetic (sheet a) = sheet (fun x => 2 * (a x - a (after 0 x))) := by
  funext k x
  fin_cases k <;>
    simp [magnetic, coDiv, Fin.sum_univ_three, diff, twoSites_before, after_one,
      after_two, flux, sheet, twoSites_twice]
  ring

/-- The actual, unwrapped flux at (2,0,0) can be prescribed exactly. -/
def pulse (B : ℝ) : Plane := fun x => B * occupied x

theorem pulse_zero : pulse 0 = 0 := by funext x; simp [pulse]

theorem pulse_flux (B : ℝ) : flux (sheet (pulse B)) 2 0 0 = B := by
  simp [sheet_flux, pulse, occupied, shifted_ne]

/-- Variables are the common real phase, A₂ and E₂. -/
def initial (a : Plane) : Reduced := (0, a, 0)

/-- Sign convention for the physical source, including the electric charge. -/
def source (q : ℝ) (a : Plane) : Plane :=
  fun x => -2 * q * (occupied x * Real.cos (q * a x))

def field (q : ℝ) (s : Reduced) : Reduced :=
  (fun x => -Real.sin (q * s.2.1 x), -s.2.2,
    fun x => 2 * (s.2.1 x - s.2.1 (after 0 x)) - source q s.2.1 x)

def Orbit (q : ℝ) (s : ℝ → Reduced) : Prop := ∀ t, HasDerivAt s (field q (s t)) t

def potential (s : Reduced) := sheet s.2.1
def electric (s : Reduced) := sheet s.2.2

end SeedCore.V5.LightU
