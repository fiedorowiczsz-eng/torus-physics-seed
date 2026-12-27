import SeedCore.V5.Witness.TwistParticle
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

theorem transverse (q a : ℝ) (b : Bool) (w : ℂ) (j : Fin 3) (hj : j ≠ 2) (x : Pt) :
    diracWilsonCurrent 0 q (stripe a) (particle b w) j x = 0 := by
  simp only [diracWilsonCurrent,wilsonLinkCurrent,zero_mul,add_zero,diracCurrent,
    chiralLinkCurrent,particle]
  cases high b x <;> cases high b (after j x) <;> fin_cases j <;>
    simp_all [unit,pairInner,pauli,linearStep]

theorem longitudinal (b : Bool) (w z : ℂ) (x : Pt) :
    (pairInner (particle b w x).1 (pauli 2 (z • (particle b w x).1))).re -
      (pairInner (particle b w x).2 (pauli 2 (z • (particle b w x).2))).re =
    (if high b x then 1 else -1) * (‖w‖ ^ 2 * z.re) := by
  have h₁ : pauli 2 (particle b w x).1 = (particle b w x).1 := by
    unfold particle
    cases high b x <;> simp [unit,pauli,linearStep]
  have h₂ : pauli 2 (particle b w x).2 = (particle b w x).2 := by
    unfold particle
    cases high b x <;> simp [unit,pauli,linearStep]
  rw [pauli_smul,pauli_smul,h₁,h₂,pairInner_smul_right,pairInner_smul_right,
    pairInner_self,pairInner_self]
  unfold particle
  cases high b x <;> simp [unit,turn,normSq,mul_comm,-Complex.ofReal_pow]

theorem current_z {q : ℝ} (hq : q ≠ 0) (b : Bool) (u : ℝ) (w : ℂ) (x : Pt) :
    diracWilsonCurrent 0 (charge q b) (stripe (u/q)) (particle b w) 2 x =
    (if high b x then 1 else -1) * (‖w‖ ^ 2 * Real.cos (pitch+u)) := by
  let z := directional (high b x) (pitch+u)
  have f := hop_next hq b u w x
  have h₁ : star (gridLink (charge q b) (stripe (u/q)) 2 x) • (particle b w (after 2 x)).1 =
      z • (particle b w x).1 := congrArg Prod.fst f
  have h₂ : star (gridLink (charge q b) (stripe (u/q)) 2 x) • (particle b w (after 2 x)).2 =
      z • (particle b w x).2 := congrArg Prod.snd f
  have he : z.re = Real.cos (pitch+u) := by
    unfold z
    cases high b x <;> simp [directional,turn,fourierPhase_eq,rot,
      -Complex.ofReal_sin,-Complex.ofReal_cos]
  simp only [diracWilsonCurrent,wilsonLinkCurrent,zero_mul,add_zero,diracCurrent,
    chiralLinkCurrent,h₁,h₂,one_mul,neg_mul,← sub_eq_add_neg,longitudinal,he]

theorem current {q : ℝ} (hq : q ≠ 0) (u : ℝ) (w : ℂ) :
    twoSpeciesCurrent 0 q (stripe (u/q)) (particle false w) (particle true w) =
    stripe (-2 * ‖w‖^2 * Real.cos (pitch+u)) := by
  funext j x
  change diracWilsonCurrent 0 (charge q false) _ _ j x -
    diracWilsonCurrent 0 (charge q true) _ _ j x = _
  by_cases hj : j = 2
  · subst j
    rw [current_z hq,current_z hq]
    simp only [high,stripe,side,ite_true]
    rcases Bool.eq_false_or_eq_true (band x) with h | h <;> simp [h] <;> ring
  · rw [transverse _ _ _ _ _ hj,transverse _ _ _ _ _ hj]
    simp [stripe,hj]

end SeedCore.V5.Twist
