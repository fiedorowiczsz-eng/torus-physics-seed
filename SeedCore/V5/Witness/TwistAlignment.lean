import SeedCore.V5.Witness.TwistParticle
import SeedCore.V5.Witness.PairNAlignment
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

open SeedCore.V5.B1Restrict

theorem orthogonal (w : ℂ) (x : Pt) :
    diracInner (particle true w x) (particle false w x) = 0 := by
  unfold particle high
  cases band x <;> simp [unit,diracInner,pairInner]

theorem mixed (b : Bool) (w : ℂ) (a : Fin 3) (x : Pt) :
    mixedCoeff 0 a (particle b w x) (particle (!b) w (after a x)) = 0 := by
  fin_cases a <;> cases b <;> cases hb : band x <;>
    simp [mixedCoeff,diracInner,hop,particle,high,band_next,hb,unit,pauli,linearStep,pairInner]

theorem aligned {u : SeedPair} (hu : normSq u = 1) (w : ℂ) (q : ℝ) (A : LinkArray box)
    {l v : ℝ} (hv : l = 0 ∨ v^2 = 1) :
    let Ψ := join u (particle true w) (particle false w)
    densityAligned u Ψ ∧ currentAligned u 0 (embed u q A) Ψ ∧ scalarBalanced u l v 0 Ψ := by
  refine ⟨(densityAligned_iff hu _ _).mpr (orthogonal w), (currentAligned_iff hu _ _ _ _ _).mpr ?_,
    (scalarBalanced_zero hu l v _).mpr hv⟩
  intro a x
  have hp := mixed true w a x
  have hd := mixed false w a x
  simp only [Bool.not_true,Bool.not_false] at hp hd
  rw [hp,hd,star_zero]

end SeedCore.V5.Twist
