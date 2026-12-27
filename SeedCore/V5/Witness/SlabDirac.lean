import SeedCore.V5.Witness.SlabSpin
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

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

abbrev Amp := Site → SeedPair

def up (v : Amp) : DiracField twoSites := fun x => plus (v x)
def dn (v : Amp) : DiracField twoSites := fun x => minus (v x)
def flip (v : Amp) : Amp := fun x => rev (v x)
def colours (v : Amp) : DoubletField twoSites := fun x => both (v x)

theorem zphase (q : ℝ) (a : Plane) (x : Site) :
    gridLink (-q) (sheet a) 2 x = star (gridLink q (sheet a) 2 x) := by
  simp only [gridLink,neg_mul,phase_neg]

theorem trivial_link (q : ℝ) (a : Plane) {j : Fin 3} (hj : j ≠ 2) (x : Site) :
    gridLink q (sheet a) j x = 1 := by simp [gridLink,sheet,hj,fourierPhase]

def vz (q : ℝ) (a : Plane) (x : Site) : ℂ :=
  let z := gridLink q (sheet a) 2 x
  (-Complex.I) * (2 : ℂ)⁻¹ * (star z - z)

def mw (m r q : ℝ) (a : Plane) (f : Site → ℂ) (x : Site) : ℂ :=
  let z := gridLink q (sheet a) 2 x
  (m : ℂ) * f x + ((r / 2 : ℝ) : ℂ) *
    ((2 * f x - f (after 0 x) - f (after 0 x)) +
     (2 * f x - star z * f x - z * f x))

def twoH (m r q : ℝ) (a : Plane) (v : Amp) : Amp := fun x =>
  (vz q a x * (v x).1 + mw m r q a (fun y => (v y).2) x,
   -vz q a x * (v x).2 + mw m r q a (fun y => (v y).1) x)

theorem twoH_neg (m r q : ℝ) (a : Plane) (v : Amp) :
    twoH m r (-q) a (flip v) = flip (twoH m r q a v) := by
  funext x
  have hz : vz (-q) a x = -vz q a x := by rw [vz,zphase,vz]; simp only [star_star]; ring
  have hw (f : Site → ℂ) : mw m r (-q) a f x = mw m r q a f x := by
    simp only [mw,zphase,star_star]
    ring
  simp only [twoH,flip,rev,hz,hw,neg_neg]

theorem mass_sheet (m r q : ℝ) (a : Plane) (f : Site → SeedPair) (x : Site) :
    massWilsonOp m r q (sheet a) f x =
      (mw m r q a (fun y => (f y).1) x,mw m r q a (fun y => (f y).2) x) := by
  have hu := trivial_link q a (j := 0) (by decide)
  have hv := trivial_link q a (j := 1) (by decide)
  apply Prod.ext <;>
    simp [massWilsonOp,wilsonLap,Fin.sum_univ_three,twoSites_before,after_one,after_two,hu,hv,mw] <;>
    ring_nf <;> simp

theorem kinetic_sheet (s q : ℝ) (a : Plane) (f : Site → SeedPair) (x : Site) :
    weylKin s q (sheet a) f x =
      ((s : ℂ) * vz q a x * (f x).1,-(s : ℂ) * vz q a x * (f x).2) := by
  have hu := trivial_link q a (j := 0) (by decide)
  have hv := trivial_link q a (j := 1) (by decide)
  apply Prod.ext <;>
    simp [weylKin,covDiff,Fin.sum_univ_three,twoSites_before,after_one,after_two,pauli,
      linearStep,hu,hv,vz] <;> ring

theorem H_up (m r q : ℝ) (a : Plane) (v : Amp) :
    diracWilsonH m r q (sheet a) (up v) = up (twoH m r q a v) := by
  funext x
  simp [diracWilsonH,kinetic_sheet,mass_sheet,up,plus,twoH,mw]

theorem H_dn (m r q : ℝ) (a : Plane) (v : Amp) :
    diracWilsonH m r q (sheet a) (dn v) = dn (twoH m r q a v) := by
  funext x
  simp [diracWilsonH,kinetic_sheet,mass_sheet,dn,minus,twoH,mw]

theorem H_rev (m r q : ℝ) (a : Plane) (v : Amp) :
    diracWilsonH m r q (sheet a) (up (flip v)) = up (flip (twoH m r (-q) a v)) := by
  have h := twoH_neg m r (-q) a v
  rw [neg_neg] at h
  rw [H_up,h]

end SeedCore.V5.Slab
