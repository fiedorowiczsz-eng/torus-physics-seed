import SeedCore.V5.YangMills.B1RestrictOscillation
import SeedCore.V5.YangMills.B1RestrictAxial

/-!
# Jawna trajektoria o częstości ω z pełnym G bez tła

Pola A, E i cały rzeczywisty strumień znikają identycznie.
Do uzyskania tego ruchu nie trzeba stawiać warunków na r, q
ani na wymiary okresowej kraty.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


namespace Oscillation

open Real (cos sin)
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {m g ω : ℝ}

theorem constant_chiral (m r g q : ℝ) (X : DiracSpinor) (x : Sites n) :
    chiralDW m r g q 0 (fun _ => X) x =
      (((m : ℂ) - (g : ℂ) * Complex.I) • X.2, ((m : ℂ) + (g : ℂ) * Complex.I) • X.1) := by
  have hh : diracWilsonH m r q 0 (fun _ => X) x =
      diracWilsonH 0 r q 0 (fun _ => X) x + ((m : ℂ) • X.2,(m : ℂ) • X.1) := by
    apply Prod.ext <;> simp [diracWilsonH,massWilsonOp] <;> abel
  rw [chiralDW,hh,massless_constant,zero_add]
  apply Prod.ext <;> simp only [axial,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;>
    module

def amplitude (m g ω t : ℝ) : ℂ :=
  ((g : ℂ) - (m : ℂ) * Complex.I) * ((sin (ω * t) / ω : ℝ) : ℂ)

def state (u : SeedPair) (m g ω t : ℝ) : DoubletField n :=
  pair u (cos (ω * t)) (amplitude m g ω t)

theorem amplitude_im (m g ω t : ℝ) :
    (amplitude m g ω t).im = -m * (sin (ω * t) / ω) := by
  simp [amplitude,Complex.mul_im,-Complex.ofReal_sin]

theorem cos_rate (hw : ω ≠ 0) (he : m ^ 2 + g ^ 2 = ω ^ 2) (t : ℝ) :
    HasDerivAt (fun s => (cos (ω * s) : ℂ))
      (-Complex.I * (((m : ℂ) - (g : ℂ) * Complex.I) * amplitude m g ω t)) t := by
  have hd : HasDerivAt (fun s => cos (ω * s)) (-sin (ω * t) * ω) t := by
    simpa only [Function.comp_def,mul_one] using
      (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)
  have hc : HasDerivAt (fun s => (cos (ω * s) : ℂ)) ((-sin (ω * t) * ω : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  refine hc.congr_deriv ?_
  apply Complex.ext <;> simp [amplitude,Complex.mul_re,Complex.mul_im,-Complex.ofReal_sin]
  · field_simp
    nlinarith [congrArg (fun z => z * sin (ω * t)) he]
  · ring

theorem amplitude_rate (hw : ω ≠ 0) (m g t : ℝ) :
    HasDerivAt (amplitude m g ω)
      (-Complex.I * (((m : ℂ) + (g : ℂ) * Complex.I) * (cos (ω * t) : ℂ))) t := by
  have hd : HasDerivAt (fun s => sin (ω * s) / ω) (cos (ω * t)) t := by
    simpa only [Function.comp_def,mul_one,mul_div_cancel_right₀ _ hw] using
      ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)).div_const ω
  have hc : HasDerivAt (fun s => ((sin (ω * s) / ω : ℝ) : ℂ)) (cos (ω * t) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  refine (hc.const_mul ((g : ℂ) - (m : ℂ) * Complex.I)).congr_deriv ?_
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem solution (hu : normSq u = 1) (hw : ω ≠ 0) (he : m ^ 2 + g ^ 2 = ω ^ 2) (r q : ℝ) :
    embeddedJRMaxwell (n := n) u m r g q (state u m g ω) 0 0 := by
  refine ⟨?_,?_,?_⟩
  · apply (jrEvolution_iff hu m r g q 0
      (fun t _ => p (cos (ω * t)) (amplitude m g ω t))
      (fun t _ => d (cos (ω * t)) (amplitude m g ω t))).mpr
    constructor
    · intro t x
      simp only [Pi.zero_apply,constant_chiral,SpinDeriv,p,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,mul_zero]
      exact ⟨cos_rate hw he t,hasDerivAt_const _ _,amplitude_rate hw m g t,hasDerivAt_const _ _⟩
    · intro t x
      simp only [Pi.zero_apply,constant_chiral,SpinDeriv,d,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,mul_zero,Complex.ofReal_neg,neg_mul (g : ℂ),sub_neg_eq_add,← sub_eq_add_neg]
      exact ⟨hasDerivAt_const _ _,amplitude_rate hw m g t,hasDerivAt_const _ _,cos_rate hw he t⟩
  · intro t a x
    simp only [Pi.zero_apply,neg_zero]
    exact hasDerivAt_const _ _
  · intro t a x
    simp only [Pi.zero_apply,state,charge_current hu,magnetic_zero,sub_zero]
    exact hasDerivAt_const _ _

end Oscillation

end SeedCore.V5.B1Restrict
