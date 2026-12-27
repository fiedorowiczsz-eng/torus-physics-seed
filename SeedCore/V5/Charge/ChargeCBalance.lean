import SeedCore.V5.Charge.ChargeCCriterion
import SeedCore.V5.Charge.ChargeCSharp

/-!
# Jawna neutralna obsada hermitowskich inwolucji

Ten sam zbilansowany spinor jest izospinowo neutralny i ma zerową
wartość oczekiwaną zarówno dla axial, jak i dla iΓᵢΓⱼ, i ≠ j.
Inwolucyjność zapewnia, że generator nie zeruje takiego spinora.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_EmbeddedJRMaxwell (jrInner_conj)

def gammaProbe (i : Fin 5) : IsoSpinor := onSpin (gamma i) (balancedWeyl 1 1)

theorem gamma_probe_orthogonal {i j : Fin 5} (h : i < j) :
    jrInner (gammaProbe i) (gammaProbe j) = 0 := by
  fin_cases i <;> fin_cases j <;> first
    | exact (not_le_of_gt h (by decide)).elim
    | simp [gammaProbe,onSpin,gamma,alphaEnd,betaEnd,axialEnd,balancedWeyl,
        jrInner,Fin.sum_univ_two,diracInner,pairInner,alphaSpin,pauli,linearStep,betaSpin,axial]

theorem missing_balanced {i j : Fin 5} (h : i ≠ j) :
    jrInner (balancedWeyl 1 1) (spinLift (missingPair i j) (balancedWeyl 1 1)) = 0 := by
  have he : jrInner (gammaProbe i) (gammaProbe j) = 0 := by
    rcases lt_or_gt_of_ne h with hl | hg
    · exact gamma_probe_orthogonal hl
    · rw [← jrInner_conj,gamma_probe_orthogonal hg,star_zero]
  rw [← mul_zero Complex.I,← he]
  simp only [jrInner,spinLift_apply,onSpin,missing_apply,spin_scale_right,
    Finset.mul_sum,gammaProbe,gamma_self i _ _]

theorem axial_balanced :
    jrInner (balancedWeyl 1 1) (onSpin axial (balancedWeyl 1 1)) = 0 := by
  simp [jrInner,Fin.sum_univ_two,balancedWeyl,diracInner,pairInner,onSpin,axial]

def BalancedInvolution (Q : Internal) : Prop :=
  (∀ X, Q (Q X) = X) ∧ jrInner (balancedWeyl 1 1) (Q (balancedWeyl 1 1)) = 0

theorem BalancedInvolution.active {Q : Internal} (h : BalancedInvolution Q) :
    Q (balancedWeyl 1 1) ≠ 0 := by
  intro hz
  have e := h.1 (balancedWeyl 1 1)
  rw [hz,map_zero] at e
  exact balanced_ne (Or.inl one_ne_zero) e.symm

theorem BalancedInvolution.negated {Q : Internal} (h : BalancedInvolution Q) :
    BalancedInvolution (-Q) := by
  refine ⟨fun X => by simp [h.1],?_⟩
  rw [LinearMap.neg_apply,← neg_one_smul ℂ,jrInner_smul,h.2,mul_zero]

theorem balanced_missing {i j : Fin 5} (h : i ≠ j) :
    BalancedInvolution (spinLift (missingPair i j)) :=
  ⟨fun X => funext fun a => missing_twice h (X a),missing_balanced h⟩

theorem parity_square {n : Fin 3 → ℕ} (x : Sites n) : paritySign x * paritySign x = 1 := by
  have he (k : ℕ) : ((-1 : ℂ)^k)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [← pow_two,paritySign,mul_pow,mul_pow,he,he,he,one_mul,one_mul]

theorem balanced_parity {n : Fin 3 → ℕ} (x : Sites n) :
    BalancedInvolution (parityAxial x) := by
  refine ⟨fun X => ?_,?_⟩
  · rw [parity_apply,parity_apply,onSpin_scale axial_linear,smul_smul,parity_square,one_smul]
    exact funext fun i => axial_involution (X i)
  · rw [parity_apply,jrInner_smul,axial_balanced,mul_zero]

end SeedCore.V5.ChargeC
