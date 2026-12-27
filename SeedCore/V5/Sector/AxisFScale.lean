import SeedCore.V5.Sector.AxisFNeutral
import SeedCore.V5.Sector.AxisFFlux
import SeedCore.V5.YangMills.B1Units

/-!
# Zmiana amplitudy neutralnych danych

Przy ustalonym q każdą niezerową parę neutralną na A = E = 0 można
zmniejszyć do wnętrza gałęzi capEnergy. Rotacja prądu skaluje się
kwadratowo, więc po zmniejszeniu pozostaje niezerowa.
-/

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open SeedCore.V5 SeedCore.V5.B1YM SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (unpack scalar_alg unpack_alg axisState axisPath axis_physical)
open SeedCore.V5.B1General (motion total)
open SeedCore.V5.B1Restrict.Regular (C11)
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.AxisF

variable {n : Fin 3 → ℕ}

open SeedCore.L4_DiracWilsonConservation (flux_zero)

variable {u : SeedPair} {c : Couplings} {P D : DiracField n} {a : ℝ}

theorem scale_dirac_density (a : ℝ) (p : DiracSpinor) :
    diracDensity (a • p) = a^2 * diracDensity p := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← diracInner_self, ← diracInner_self,
    ← Complex.coe_smul]
  simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_left,
    pairInner_smul_right, Complex.star_def, Complex.conj_ofReal]
  ring

theorem scale_join (u : SeedPair) (a : ℝ) (P D : DiracField n) :
    join u (a • P) (a • D) = a • join u P D := by
  funext x
  simp only [join, Pi.smul_apply, ← Complex.coe_smul, mix_smul]

theorem scale_inner (a : ℝ) (X Y : IsoSpinor) :
    jrInner (a • X) (a • Y) = ((a^2 : ℝ) : ℂ) * jrInner X Y := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, jrInner_smul]
  have he : jrInner ((a : ℂ) • X) Y = (a : ℂ) * jrInner X Y := by
    simp only [jrInner, diracInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      pairInner_smul_left, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, mul_add]
  rw [he,Complex.ofReal_pow,sq,mul_assoc]

theorem NeutralPair.scale (h : NeutralPair P D) (ha : a ≠ 0) :
    NeutralPair (a • P) (a • D) := by
  refine ⟨⟨?_,?_⟩,?_,smul_ne_zero ha h.nonzeroP,smul_ne_zero ha h.nonzeroD⟩
  · intro x
    simp only [Pi.smul_apply, Prod.smul_snd, h.right, smul_zero]
  · intro x
    simp only [Pi.smul_apply, Prod.smul_fst, h.left, smul_zero]
  · intro x
    rw [Pi.smul_apply, Pi.smul_apply, scale_dirac_density, scale_dirac_density, h.equal]

variable [∀ b, NeZero (n b)]

theorem scale_charge_current (hu : normSq u = 1) (r q a : ℝ) (U : Links n)
    (Y : DoubletField n) :
    jrChargeCurrent u r q U (a • Y) = a^2 • jrChargeCurrent u r q U Y := by
  rw [jrCharge_eq_axis hu, jrCharge_eq_axis hu]
  funext i x
  simp only [Pi.smul_apply, smul_eq_mul, jrCurrent_eval, jrBond,
    B1Bridge.on_spin a (hop_linear _ _ _), B1Bridge.on_color, scale_inner]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem scale_curl (hu : normSq u = 1) (c : Couplings) (q a : ℝ)
    (P D : DiracField n) (i j : Fin 3) (x : Sites n) :
    sourceCurl u c q (axisState u q (join u (a • P) (a • D)) 0 0) i j x =
      a^2 * sourceCurl u c q (axisState u q (join u P D) 0 0) i j x := by
  simp only [sourceCurl, axisState, scale_join, scale_charge_current hu,
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem scale_ceiling (hy : c.gY = 0) (u : SeedPair) (q : ℝ)
    (Y : DoubletField n) (ha : a ≠ 0) :
    energyCeiling u c.m c.r c.gY q (a • Y,0,0) =
      a^2 * energyCeiling u c.m c.r c.gY q (Y,0,0) := by
  have he : emEnergy (n := n) 0 0 = 0 := by simp [emEnergy, flux_zero]
  have hj := B1Bridge.unit_jr ha c (embed u q 0) 0 Y
  rw [hy,zero_div,smul_zero] at hj
  have hn : jrTotalNorm (a • Y,0,0) = a^2 * jrTotalNorm (Y,0,0) :=
    B1Bridge.scale_number a Y
  rw [energyCeiling, energyCeiling, hn, hy]
  simp only [jrCoupledEnergy, he, jrEnergy_no_higgs, hj]
  ring

theorem small_amplitude (hy : c.gY = 0) (u : SeedPair) (q : ℝ) (Y : DoubletField n) :
    ∃ a : ℝ, 0 < a ∧ capSmall u c.m c.r c.gY q (a • Y,0,0) := by
  obtain ⟨a,ha,hb⟩ := small_charge_for_bound
    ((2*q)^2 * energyCeiling u c.m c.r c.gY q (Y,0,0))
  refine ⟨a,ha,?_⟩
  rw [capSmall, scale_ceiling hy u q Y ha.ne']
  linarith


end SeedCore.V5.AxisF
