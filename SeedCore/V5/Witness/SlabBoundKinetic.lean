import SeedCore.V5.Witness.SlabTargets
import SeedCore.V5.Witness.PullGridJoint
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

open SeedCore.V5.PullGrid

theorem exact_vz (q : ℝ) (a : Plane) (x : Site) :
    vz q a x = -(Real.sin (q * a x) : ℂ) := by
  simp [vz,gridLink,sheet,fourierPhase_eq,rot,Complex.conj_I,
    -Complex.ofReal_cos,-Complex.ofReal_sin]
  ring_nf
  simp [Complex.I_sq]

theorem inner_block (q : ℝ) (a : Plane) (v : Amp) (x : Site) :
    (diracInner (up v x) (up (twoH 0 0 q a v) x)).re =
      -Real.sin (q * a x) * ‖(v x).1‖^2 +
       Real.sin (q * a x) * ‖(v x).2‖^2 := by
  simp [up,plus,diracInner,pairInner,twoH,mw,exact_vz,Complex.mul_re,Complex.mul_im,
    -Complex.ofReal_sin,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem kinetic_cost (q : ℝ) (a : Plane) (v : Amp) :
    -(∑ x, diracDensity (up v x)) ≤ matterEnergy 0 0 q (sheet a) (up v) := by
  rw [matterEnergy,H_up,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [inner_block]
  have h₁ := mul_le_mul_of_nonneg_right (Real.sin_le_one (q*a x)) (sq_nonneg ‖(v x).1‖)
  have h₂ := mul_le_mul_of_nonneg_right (Real.neg_one_le_sin (q*a x)) (sq_nonneg ‖(v x).2‖)
  simp only [diracDensity,up,plus,normSq,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero]
  linarith only [h₁,h₂]

end SeedCore.V5.Slab
