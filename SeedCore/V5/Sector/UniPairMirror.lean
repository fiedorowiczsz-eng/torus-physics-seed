import SeedCore.V5.Sector.OnsetSheet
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

namespace SeedCore.V5.Counterflow

open SeedCore.V5.Product SeedCore.V5.Slab SeedCore.V5.LightU SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter Topology

variable {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RState}

/-- Opposite spin, conjugate amplitudes and reversed chiral slots.
The same real-linear map works for both Yukawa operators. -/
def dual (v : Amp) : DiracField twoSites := dn (fun x => star (v x))

theorem dual_expectation (b : Mode) (v : Amp) (x : Site) :
    moment b (up v x) = moment b (dual v x) := by
  cases b <;>
    simp [moment,massOp,axial,betaSpin,up,plus,dual,dn,minus,diracInner,pairInner,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem dual_neutral (v : Amp) (x : Site) :
    diracInner (up v x) (dual v x) = 0 ∧ diracDensity (up v x) = diracDensity (dual v x) := by
  simp [up,plus,dual,dn,minus,diracInner,diracDensity,pairInner,normSq]
  ring

theorem dual_current (q : ℝ) (a : Plane) (v : Amp) (j : Fin 3) (x : Site) :
    twoSpeciesCurrent 0 q (sheet a) (dual v) (up v) j x = 0 := by
  fin_cases j <;>
    simp [twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,wilsonLinkCurrent,
      chiralLinkCurrent,up,plus,dual,dn,minus,pairInner,pauli,linearStep,
      after_two,zphase,Complex.mul_re,Complex.mul_im]
  ring

theorem dual_matter (b : Mode) (q y : ℝ) (a φ : Plane) (v : Amp) (x : Site) :
    (-Complex.I) • radialDW b 0 0 (-y) q (sheet a) φ (dual v) x =
    minus (star (waveRate b (Real.sin (q * a x)) (y * φ x) (v x))) := by
  rw [dual,radialDW,H_dn]
  cases b <;> simp [twoH,dn,minus,waveRate,offDiag,massOp,axial,betaSpin,mw,sine_vz,-Complex.ofReal_sin] <;>
    constructor <;> ring

end SeedCore.V5.Counterflow
