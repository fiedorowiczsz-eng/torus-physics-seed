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

/-! A genuine nonconstant Higgs oscillation. The two sites have opposite
mass polarizations, so that the local sources persist with opposite signs.
For r = 0 the centred kinetic term on this torus vanishes. The current
still has to be tested separately on all three kinds of bonds. -/

namespace Standing

def sign (x : Sites twoSites) : ℝ := if x 0 = 0 then 1 else -1

theorem sign_sq (x : Sites twoSites) : sign x ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

theorem shift (x : Sites twoSites) : sign (after 0 x) = -sign x := by
  unfold sign after
  rw [Function.update_self]
  generalize x 0 = k
  fin_cases k <;> norm_num [twoSites]

theorem trivial_step (a : Fin 3) (ha : a ≠ 0) (x : Sites twoSites) : after a x = x := by
  have hz : (1 : Fin (twoSites a)) = 0 := by
    fin_cases a
    · exact False.elim (ha rfl)
    · decide
    · decide
  rw [after, hz, add_zero, Function.update_eq_self]

theorem lap_sign (z : ℝ) (x : Sites twoSites) :
    lap (fun y => 1 + z * sign y) x = -4 * z * sign x := by
  simp only [lap, Fin.sum_univ_three, twoSites_before, trivial_step 1 (by decide),
    trivial_step 2 (by decide), shift]
  ring

def spinField (b : Mode) (s : Sites twoSites → ℝ) (u : SeedPair)
    (θ : ℝ → Sites twoSites → ℝ) (t : ℝ) : DiracField twoSites :=
  fun x => wave b (s x) u (θ t x)

theorem spinField_current (b : Mode) (q : ℝ) {s : Sites twoSites → ℝ}
    (hs : ∀ x, s x ^ 2 = 1) {u : SeedPair} (hu : pairInner u (pauli 0 u) = 0)
    (θ : ℝ → Sites twoSites → ℝ) (t : ℝ) (a : Fin 3) (x : Sites twoSites) :
    diracWilsonCurrent 0 q 0 (spinField b s u θ t) a x = 0 := by
  by_cases ha : a = 0
  · subst a
    simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
      zero_mul, spinField, wave, basisSpin, Prod.smul_fst, Prod.smul_snd,
      pauli_smul, pairInner_smul_left, pairInner_smul_right, hu, mul_zero,
      Complex.zero_re, add_zero]
  · exact current_same 0 q _ _ _ (by rw [trivial_step a ha]) (wave_kinetic b (hs x) u _ a)

theorem spinField_evolves {b : Mode} {m : ℝ} (hm : b = .scalar ∨ m = 0)
    (q g : ℝ) {s : Sites twoSites → ℝ} (hs : ∀ x, s x ^ 2 = 1) (u : SeedPair)
    {θ h : ℝ → Sites twoSites → ℝ}
    (hd : ∀ t x, HasDerivAt (fun z => θ z x) (s x * (m + g * h t x)) t)
    (t : ℝ) (x : Sites twoSites) :
    HasDerivAt (fun z => spinField b s u θ z x)
      ((-Complex.I) • radialDW b m 0 g q 0 (h t) (spinField b s u θ t) x) t := by
  rw [radialDW, twoSites_hamiltonian, Complex.ofReal_zero, zero_smul, add_zero]
  unfold spinField
  rw [wave_block hm (hs x)]
  exact wave_deriv (hd t x) b (s x) u

def radius (g t : ℝ) (x : Sites twoSites) : ℝ :=
  1 + g * (Real.cos (2 * t) - 1) * sign x

def velocity (g t : ℝ) (x : Sites twoSites) : ℝ :=
  -2 * g * Real.sin (2 * t) * sign x

def angle (g m y : ℝ) (s : Sites twoSites → ℝ) (t : ℝ) (x : Sites twoSites) : ℝ :=
  s x * (m * t + y * (t + g * (Real.sin (2 * t) / 2 - t) * sign x))

theorem cos_deriv (t : ℝ) :
    HasDerivAt (fun z => Real.cos (2 * z)) (-Real.sin (2 * t) * 2) t := by
  simpa only [Function.comp_def, mul_one] using
    (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id' t).const_mul 2)

theorem sin_deriv (t : ℝ) :
    HasDerivAt (fun z => Real.sin (2 * z)) (Real.cos (2 * t) * 2) t := by
  simpa only [Function.comp_def, mul_one] using
    (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id' t).const_mul 2)

theorem angle_deriv (g m y : ℝ) (s : Sites twoSites → ℝ) (t : ℝ) (x : Sites twoSites) :
    HasDerivAt (fun z => angle g m y s z x) (s x * (m + y * radius g t x)) t := by
  have h := hasDerivAt_id' t
  have k := ((((sin_deriv t).div_const 2).sub h).const_mul g).mul_const (sign x)
  refine (((h.const_mul m).add ((h.add k).const_mul y)).const_mul (s x)).congr_deriv ?_
  unfold radius
  ring

theorem radius_deriv (g t : ℝ) (x : Sites twoSites) :
    HasDerivAt (fun z => radius g z x) (velocity g t x) t := by
  refine (((((cos_deriv t).sub_const 1).const_mul g).mul_const (sign x)).const_add 1).congr_deriv ?_
  unfold velocity
  ring

theorem velocity_deriv (g t : ℝ) (x : Sites twoSites) :
    HasDerivAt (fun z => velocity g z x) (lap (radius g t) x - 4 * g * sign x) t := by
  refine (((sin_deriv t).const_mul (-2 * g)).mul_const (sign x)).congr_deriv ?_
  unfold radius
  rw [lap_sign]
  ring

end Standing

end SeedCore.V5.RadialU
