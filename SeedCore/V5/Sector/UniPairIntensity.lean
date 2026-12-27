import SeedCore.V5.Sector.UniPairMirror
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

theorem intensity {p : ℝ → SeedPair} {k y t : ℝ}
    (h : HasDerivAt p (waveRate b k y (p t)) t) :
    HasDerivAt (fun s => massZ (p s)) (2 * y * massY b (p t)) t ∧
    HasDerivAt (fun s => normSq (p s)) 0 t := by
  obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp h
  have ha := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hl.star.mul hl)
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hr.star.mul hr)
  have hm : (fun s => massZ (p s)) =
      (fun s => (star (p s).1 * (p s).1).re - (star (p s).2 * (p s).2).re) := by
    funext s
    exact Complex.sub_re _ _
  have hn : (fun s => normSq (p s)) =
      (fun s => (star (p s).1 * (p s).1).re + (star (p s).2 * (p s).2).re) := by
    funext s
    simp [normSq,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  rw [hm,hn]
  refine ⟨(ha.sub he).congr_deriv ?_,(ha.add he).congr_deriv ?_⟩ <;>
    cases b <;> simp [waveRate,offDiag,massY,mixX,mixY,Complex.mul_re,Complex.mul_im] <;> ring

def startSpin : SeedPair := (2,1 + Complex.I)

theorem initial_values (b : Mode) :
    normSq startSpin = 6 ∧ massZ startSpin = 2 ∧ massX b startSpin = 4 ∧
    massY b startSpin = (if b = .scalar then 4 else -4) := by
  cases b <;> norm_num [normSq,startSpin,massZ,massX,massY,mixX,mixY,
    Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]

end SeedCore.V5.Counterflow
