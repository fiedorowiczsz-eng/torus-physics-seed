import SeedCore.V5.Witness.LightUMatter
import SeedCore.V5.Witness.LightUODE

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
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LightU

/-!
With identity colour links the scalar phase acts on each colour with
the same electric charge. We first establish the operator identity
for arbitrary spinors, then compute its action on the four modes.
-/

theorem pair_scalar (z : ℂ) (V : Fin 2 → SeedPair) (j : Fin 2) :
    isoActPair (z • (1 : Mat2)) V j = z • V j := by
  have h := actSpinor_smul z 1 (fun i => (V i, 0))
  rw [actSpinor_one] at h
  exact congrArg (fun X : IsoSpinor => (X j).1) h

theorem cov_colour (Q : ℝ) (A : LinkArray twoSites) (k : Fin 3)
    (V : Site → Fin 2 → SeedPair) (x : Site) (j : Fin 2) :
    jrCovDiff (parallelLink Q (fun _ _ => 1) A) k V x j =
      covDiff Q A k (fun y => V y j) x := by
  simp only [jrCovDiff, parallelLink, conjTranspose_smul, star_star, conjTranspose_one,
    pair_scalar, covDiff, one_div]

theorem op_colour (b : Mode) (Q : ℝ) (A : LinkArray twoSites)
    (Φ : Scalar twoSites) (X : DoubletField twoSites) (x : Site) (j : Fin 2) :
    op b 0 0 0 (parallelLink Q (fun _ _ => 1) A) Φ X x j =
      diracWilsonH 0 0 Q A (fun y => X y j) x := by
  simp [op, onsiteY, jrDiracH, jrWeylKin, cov_colour, diracWilsonH, massWilsonOp, weylKin]

theorem cov_transverse (Q : ℝ) (a : Plane) (k : Fin 3) (hk : k ≠ 2)
    (v : Site → SeedPair) (x : Site) : covDiff Q (sheet a) k v x = 0 := by
  simp [covDiff, gridLink, sheet, hk, fourierPhase, twoSites_before]

theorem cov_longitudinal (Q : ℝ) (a : Plane) (v : Site → SeedPair) (x : Site) :
    covDiff Q (sheet a) 2 v x = (-Complex.I * (Real.sin (Q * a x) : ℂ)) • v x := by
  have he (r : ℝ) :
      (2 : ℂ)⁻¹ * (star (rot r) - rot r) = -Complex.I * (Real.sin r : ℂ) := by
    simp only [rot, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [covDiff, gridLink, sheet, ite_true, twoSites_before, after_two,
    fourierPhase_eq, ← sub_smul, smul_smul, he]

theorem weyl_sheet (σ Q : ℝ) (a : Plane) (v : Site → SeedPair) (x : Site) :
    weylKin σ Q (sheet a) v x =
      (-(σ : ℂ) * (Real.sin (Q * a x) : ℂ)) • pauli 2 (v x) := by
  have hp (k : Fin 3) : pauli k 0 = 0 := by
    fin_cases k <;> simp [pauli, linearStep]
  simp only [weylKin, Fin.sum_univ_three, cov_transverse Q a 0 (by decide),
    cov_transverse Q a 1 (by decide), cov_longitudinal, hp, smul_zero, zero_add,
    pauli_smul, smul_smul]
  congr 1
  linear_combination ((σ : ℂ) * (Real.sin (Q * a x) : ℂ)) * Complex.I_sq

/-- Both signs of charge give the same eigenvalue. The opposite sign
of the velocity is essential to this identity. -/
theorem dw_mode (q : ℝ) (s : Reduced) (i j : Fin 2) (x : Site) :
    diracWilsonH 0 0 (-pol i * q) (potential s) (fun y => matter s.1 i y j) x =
      (Real.sin (q * s.2.1 x) : ℂ) • matter s.1 i x j := by
  fin_cases i <;> fin_cases j <;> apply Prod.ext <;> apply Prod.ext <;>
    simp [diracWilsonH, massWilsonOp, potential, weyl_sheet, pol, matter, spin, pauli,
      linearStep]

theorem spinH_colour (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ)
    (s : Reduced) (i j : Fin 2) (x : Site) :
    spinH (model l hl b q) (lift s).1 i x j =
      diracWilsonH 0 0 (-pol i * q) (potential s) (fun y => matter s.1 i y j) x := by
  simp only [spinH, linksAt, model, duo, zeroMass, Model.y, zero_mul, lift, op_colour]

theorem spinH_mode (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ)
    (s : Reduced) (i : Fin 2) (x : Site) :
    spinH (model l hl b q) (lift s).1 i x =
      (Real.sin (q * s.2.1 x) : ℂ) • matter s.1 i x := by
  funext j
  simp only [spinH_colour, dw_mode, Pi.smul_apply]

theorem spin_scale (i : Fin 2) (z : ℂ) : spin i z = z • spin i 1 := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [spin]

variable {s : ℝ → Reduced} {q : ℝ}

theorem Orbit.amp_rate (h : Orbit q s) (t : ℝ) (x : Site) :
    HasDerivAt (fun u => amp (s u).1 x)
      ((-Complex.I * (Real.sin (q * (s t).2.1 x) : ℂ)) * amp (s t).1 x) t := by
  by_cases hx : x = 0
  · simp only [amp, ite_eq_left hx]
    refine ((hasDerivAt_rot _).scomp t (h.phase_rate t x)).congr_deriv ?_
    rw [Complex.real_smul, Complex.ofReal_neg]
    ring
  · simp only [amp, ite_eq_right hx, mul_zero]
    exact hasDerivAt_const _ _

theorem Orbit.matter_rate (h : Orbit q s) (t : ℝ) (i : Fin 2) (x : Site) :
    HasDerivAt (fun u => matter (s u).1 i x)
      ((-Complex.I) • (Real.sin (q * (s t).2.1 x) : ℂ) • matter (s t).1 i x) t := by
  have he (u : ℝ) : matter (s u).1 i x = amp (s u).1 x • spin i 1 := spin_scale i _
  simp only [he, smul_smul]
  refine ((h.amp_rate t x).smul_const (spin i 1)).congr_deriv ?_
  rw [mul_assoc]

end SeedCore.V5.LightU
