import SeedCore.V5.Sector.RadialUWave

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! A massive chiral solution with unit Higgs field. The bare mass and
axial mass are diagonalized together at zero spatial momentum. Choosing
opposite frequency signs cancels the source for every m and r, without
forcing either individual axial expectation to vanish. -/

namespace Polar

def coeff (m g : ℝ) : ℂ := (m : ℂ) + (g : ℂ) * Complex.I

def spin (m g ω t : ℝ) (u : SeedPair) : DiracSpinor :=
  rot (-(ω * t)) • ((ω : ℂ) • u, coeff m g • u)

variable {m g ω : ℝ}

theorem coeff_norm (hw : ω ^ 2 = m ^ 2 + g ^ 2) :
    star (coeff m g) * coeff m g = (ω : ℂ) * ω := by
  apply Complex.ext <;> simp [coeff, Complex.mul_re, Complex.mul_im]
  <;> nlinarith

theorem coeff_mixed (hw : ω ^ 2 = m ^ 2 + g ^ 2) :
    ((m : ℂ) - (g : ℂ) * Complex.I) * coeff m g = (ω : ℂ) * ω := by
  rw [← coeff_norm hw]
  have hs : star (coeff m g) = (m : ℂ) - (g : ℂ) * Complex.I := by
    simp [coeff, sub_eq_add_neg]
  rw [hs]

theorem eigen (hw : ω ^ 2 = m ^ 2 + g ^ 2) (t : ℝ) (u : SeedPair) :
    (m : ℂ) • betaSpin (spin m g ω t u) + (g : ℂ) • axial (spin m g ω t u) =
      (ω : ℂ) • spin m g ω t u := by
  apply Prod.ext
  · simp only [spin, betaSpin, axial, Prod.fst_add, Prod.smul_fst, Prod.smul_snd]
    calc
      _ = rot (-(ω * t)) • (((m : ℂ) - (g : ℂ) * Complex.I) * coeff m g) • u := by module
      _ = _ := by rw [coeff_mixed hw]; module
  · simp only [spin, coeff, betaSpin, axial, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    module

theorem spin_deriv (m g ω t : ℝ) (u : SeedPair) :
    HasDerivAt (fun s => spin m g ω s u)
      ((-Complex.I) • ((ω : ℂ) • spin m g ω t u)) t := by
  have hd := ((hasDerivAt_rot (-(ω * t))).scomp t
    ((hasDerivAt_id' t).const_mul ω).neg).smul_const ((ω : ℂ) • u, coeff m g • u)
  refine hd.congr_deriv ?_
  simp only [Complex.real_smul, spin, Complex.ofReal_neg, smul_smul, mul_one]
  congr 1
  ring

theorem inner_phase (t : ℝ) (z w : ℂ) (u v : SeedPair) :
    pairInner (rot t • z • u) (rot t • w • v) = star z * w * pairInner u v := by
  rw [pairInner_smul_left, pairInner_smul_right, ← mul_assoc, rot_star_mul_self, one_mul,
    pairInner_smul_left, pairInner_smul_right, mul_assoc]

theorem density (hw : ω ^ 2 = m ^ 2 + g ^ 2) (t : ℝ) {u : SeedPair}
    (hu : normSq u = 1) : diracDensity (spin m g ω t u) = 2 * ω ^ 2 := by
  apply Complex.ofReal_injective
  rw [← diracInner_self]
  simp only [diracInner, spin, Prod.smul_fst, Prod.smul_snd, inner_phase]
  simp only [pairInner_self, hu, coeff_norm hw, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  rw [Complex.star_def, Complex.conj_ofReal]
  ring

theorem axial_moment (m g ω t : ℝ) {u : SeedPair} (hu : normSq u = 1) :
    moment .chiral (spin m g ω t u) = 2 * ω * g := by
  rw [moment, massOp, axial, diracInner, pairInner_smul_right (-Complex.I),
    pairInner_smul_right Complex.I]
  simp only [spin, Prod.smul_fst, Prod.smul_snd, inner_phase, pairInner_self, hu]
  simp [coeff, Complex.mul_re, Complex.mul_im]
  ring

theorem orthogonal (m g ω t : ℝ) :
    diracInner (spin m g ω t pole) (spin m (-g) (-ω) t lower) = 0 := by
  simp [diracInner, spin, pole, lower, pairInner]

theorem kinetic (hw : ω ^ 2 = m ^ 2 + g ^ 2) (t : ℝ) (u : SeedPair) (a : Fin 3) :
    pairInner (spin m g ω t u).2 (pauli a (spin m g ω t u).2) =
      pairInner (spin m g ω t u).1 (pauli a (spin m g ω t u).1) := by
  simp only [spin, Prod.smul_snd, Prod.smul_fst, pauli_smul, inner_phase, coeff_norm hw]
  rw [Complex.star_def, Complex.conj_ofReal]

end Polar

end SeedCore.V5.RadialU
