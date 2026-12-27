import SeedCore.V5.Witness.SlabDirac
import SeedCore.V5.Sector.RadialUData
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

namespace SeedCore.V5.Onset

open SeedCore.V5.Product
open Filter Topology

open SeedCore.V5.Slab
open SeedCore.V5.RadialU

/-- Spin-up coordinates. In the chiral case the two transverse Bloch
coordinates are rotated by π/2. -/
def mixX (v : SeedPair) : ℝ := 2 * (star v.1 * v.2).re
def mixY (v : SeedPair) : ℝ := 2 * (star v.1 * v.2).im

def massX : Mode → SeedPair → ℝ
  | .chiral => mixY
  | .scalar => mixX

def massY : Mode → SeedPair → ℝ
  | .chiral => fun v => -mixX v
  | .scalar => mixY

def massZ (v : SeedPair) : ℝ := (star v.1 * v.1 - star v.2 * v.2).re

theorem expectation (b : Mode) (v : SeedPair) :
    moment b (plus v) = massX b v := by
  cases b <;> simp [moment,massOp,axial,betaSpin,plus,diracInner,pairInner,
    massX,mixX,mixY,Complex.mul_re,Complex.mul_im] <;> ring

def offDiag : Mode → ℂ
  | .chiral => -Complex.I
  | .scalar => 1

def waveRate (b : Mode) (k y : ℝ) (v : SeedPair) : SeedPair :=
  (-Complex.I * ((k : ℂ) * v.1 + (y : ℂ) * (offDiag b * v.2)),
    -Complex.I * (-(k : ℂ) * v.2 + (y : ℂ) * (star (offDiag b) * v.1)))

theorem bilinear {v : ℝ → SeedPair} {w : SeedPair} {t : ℝ} (h : HasDerivAt v w t) :
    HasDerivAt (fun s => star (v s).1 * (v s).2)
      (star w.1 * (v t).2 + star (v t).1 * w.2) t := by
  obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp h
  exact hl.star.mul hr

theorem observables {v : ℝ → SeedPair} {b : Mode} {k y t : ℝ}
    (h : HasDerivAt v (waveRate b k y (v t)) t) :
    HasDerivAt (fun s => massX b (v s)) (-2 * k * massY b (v t)) t ∧
    HasDerivAt (fun s => massY b (v s)) (2*k * massX b (v t) - 2*y * massZ (v t)) t := by
  have hx := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (bilinear h)).const_mul 2
  have hy := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (bilinear h)).const_mul 2
  cases b
  · refine ⟨hy.congr_deriv ?_,hx.neg.congr_deriv ?_⟩
    all_goals
      simp [waveRate,offDiag,Complex.mul_re,Complex.mul_im,massX,massY,massZ,mixX,mixY]
      ring
  · refine ⟨hx.congr_deriv ?_,hy.congr_deriv ?_⟩
    all_goals
      simp [waveRate,offDiag,Complex.mul_re,Complex.mul_im,massX,massY,massZ,mixX,mixY]
      ring

theorem initial_bloch (b : Mode) (v : SeedPair) (h : v = pole ∨ v = 0) :
    massX b v = 0 ∧ massX b (rev v) = 0 ∧ massY b v = 0 ∧ massY b (rev v) = 0 := by
  rcases h with rfl|rfl <;> cases b <;> simp [pole,rev,massX,massY,mixX,mixY]

theorem light_polarization : massZ pole = 1 ∧ massZ (rev pole) = -1 := by
  simp [massZ,rev,pole]

end SeedCore.V5.Onset
