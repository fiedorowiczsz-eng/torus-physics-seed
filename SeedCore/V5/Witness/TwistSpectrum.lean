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

theorem kin (σ Q a : ℝ) (ψ : Pt → SeedPair) (x : Pt) (z : ℂ)
    (ht : ∀ j, j ≠ 2 → ψ (after j x) = ψ (before j x))
    (hf : star (gridLink Q (stripe a) 2 x) • ψ (after 2 x) = z • ψ x)
    (hb : gridLink Q (stripe a) 2 (before 2 x) • ψ (before 2 x) = star z • ψ x) :
    weylKin σ Q (stripe a) ψ x = ((σ : ℂ) * z.im) • pauli 2 (ψ x) := by
  have hc (j : Fin 3) (hj : j ≠ 2) : covDiff Q (stripe a) j ψ x = 0 := by
    simp [covDiff,gridLink,stripe,hj,fourierPhase,ht j hj]
  have hp (k : Fin 3) : pauli k 0 = 0 := by
    fin_cases k <;> simp [pauli,linearStep]
  have he : z - star z = 2 * Complex.I * z.im := by
    apply Complex.ext <;> simp
    ring
  simp only [weylKin,Fin.sum_univ_three,hc 0 (by decide),hc 1 (by decide),hp,smul_zero,
    zero_add]
  simp only [covDiff,hf,hb,← sub_smul,he,pauli_smul,smul_smul]
  congr 1
  linear_combination (-(σ:ℂ) * (z.im:ℂ)) * Complex.I_sq

theorem mode {q : ℝ} (hq : q ≠ 0) (b : Bool) (u : ℝ) (w : ℂ) (x : Pt) :
    diracWilsonH 0 0 (charge q b) (stripe (u/q)) (particle b w) x =
    (Real.sin (pitch+u) : ℂ) • particle b w x := by
  let z := directional (high b x) (pitch+u)
  have f := hop_next hq b u w x
  have g := hop_prev hq b u w x
  have k₁ := kin 1 (charge q b) (u/q) (fun y => (particle b w y).1) x z
    (fun j hj => congrArg Prod.fst (along_xy b w x j hj)) (congrArg Prod.fst f) (congrArg Prod.fst g)
  have k₂ := kin (-1) (charge q b) (u/q) (fun y => (particle b w y).2) x z
    (fun j hj => congrArg Prod.snd (along_xy b w x j hj)) (congrArg Prod.snd f) (congrArg Prod.snd g)
  simp only [diracWilsonH,k₁,k₂,massWilsonOp,zero_div,Complex.ofReal_zero,zero_smul,add_zero]
  unfold z particle
  cases high b x <;> simp [unit,directional,turn,fourierPhase_eq,rot,pauli,linearStep,
    -Complex.ofReal_sin,-Complex.ofReal_cos]

end SeedCore.V5.Twist
