import SeedCore.V5.Unification.UniData
import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.YangMills.B1YMTilt
import SeedCore.V5.Unification.WardUSpin
import SeedCore.V5.Unification.WardUContinuity
import SeedCore.V5.Unification.WardUBoson
import SeedCore.V5.Unification.WardUGauss

set_option autoImplicit false
set_option maxHeartbeats 500000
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
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.WardU

/-!
Two signs and a counterexample. Both spin blocks generate nonzero torque
for explicit transverse colour tests. We also construct exact stationary
solutions with two populated flavours, weight 3/2 and signed Yukawa couplings
+3 and -3. Opposite additive charges need not cancel the matrix constraint.
-/

namespace Checks
open SeedCore.V5.B1YM.Tilt

def phase : Mode → ℂ
  | .chiral => Complex.I
  | .scalar => 1

def occupied (b : Mode) : IsoSpinor :=
  fun i => if i = 0 then ((1, 0), (phase b, 0)) else 0

theorem density_two (b : Mode) : jrDensity (occupied b) = 2 := by
  cases b <;> norm_num [jrDensity, diracDensity, normSq, occupied, phase, Fin.sum_univ_two]

theorem charge_minus_two (b : Mode) : trPair (charge (occupied b)).val axisZ.val = -2 := by
  rw [charge_pair]
  have hx : isoActSpinor axisZ.val (occupied b) = occupied b := by
    funext j
    fin_cases j <;> simp [actSpinor_apply, axisZ, occupied]
  rw [hx, jrInner_self, Complex.ofReal_re, density_two]

/-- Each flavour actually has nonzero Yukawa response along Z. -/
theorem source_six (b : Mode) : sourceY b 3 (occupied b) axisZ = 6 := by
  cases b <;> norm_num [sourceY, jrInner, Fin.sum_univ_two, diracInner, pairInner,
    actSpinor_apply, occupied, phase, axisZ, onSpin, massOp, betaSpin, axial, Complex.I_mul_I]

/-- The noncommuting Higgs and test generator give i[K,Φ] = 2Z. -/
def transverse : Color := (2 : ℝ)⁻¹ • bracket axisZ axisX

theorem transverse_bracket : bracket axisX transverse = (2 : ℝ) • axisZ := by
  have hΦ : transverse.val = Complex.I • (axisZ.val * axisX.val) := by
    change (2 : ℝ)⁻¹ • (Complex.I • (axisZ.val * axisX.val - axisX.val * axisZ.val)) = _
    rw [axes_anti, sub_neg_eq_add, smul_add, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]
  apply Subtype.ext
  change Complex.I • (axisX.val * transverse.val - transverse.val * axisX.val) =
    (2 : ℝ) • axisZ.val
  rw [hΦ, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, axes_anti, neg_mul,
    Matrix.mul_assoc, axisX_sq, Matrix.mul_one, ← smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_sub, sub_neg_eq_add, two_smul]

/-- An uncancelled onsite term would change the tested observable by -12. -/
theorem transverse_torque (b : Mode) :
    2 * (jrInner (isoActSpinor axisX.val (occupied b))
      (onsiteY b 3 transverse (occupied b))).im = -12 := by
  have hs := source_six b
  rw [onsiteY_torque, transverse_bracket, sourceY, Submodule.coe_smul, ← Complex.coe_smul,
    actSpinor_smul, jrInner_smul]
  rw [sourceY] at hs
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith

/-- The Weyl parts have the same norms and spatial spin. Their r = 0
hopping amplitudes cancel for every link matrix and every axis. -/
theorem bond_zero (b : Mode) (M : Mat2) (a : Fin 3) :
    jrBond 0 a M (occupied b) (occupied b) = 0 := by
  cases b <;> fin_cases a <;>
    norm_num [jrBond, jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply,
      occupied, phase, onSpin, hop, pauli, linearStep, Complex.I_mul_I]
  ring

def parameters (b : Mode) (q : ℝ) : Model (Fin 2) :=
  ⟨⟨0, 0, 3, 0, 1, le_rfl⟩, b, fun i => if i = 0 then 1 else q,
    fun i => if i = 0 then 1 else -1, 3 / 2, by norm_num⟩

def resting (n : Fin 3 → ℕ) (b : Mode) : World n (Fin 2) :=
  ((((fun _ _ => 1), 0), 0, fun _ _ => occupied b), 0, 0)

theorem resting_valid (n : Fin 3 → ℕ) (b : Mode) : valid (resting n b) := by
  intro a x
  simp [resting, IsSU2Mat]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/- A uniform colour mixture transported by iX. The ordinary divergence
cannot see the sign change of Z on the incoming edge. -/
def mixedLeft : IsoSpinor := fun i =>
  if i = 0 then ((1, 0), (0, 0)) else ((Complex.I, 0), (0, 0))

theorem flip_z : xLink * axisZ.val * xLinkᴴ = -axisZ.val := by
  have ha : xLink * axisZ.val = -(axisZ.val * xLink) := by
    rw [xLink, Matrix.smul_mul, Matrix.mul_smul, axes_anti, smul_neg]
  rw [ha, neg_mul, Matrix.mul_assoc, xLink_su2.2.1, Matrix.mul_one]

theorem mixed_current (a : Fin 3) (x : Sites n) :
    jrCurrent axisZ.val 0 (fun _ _ => xLink) (fun _ => mixedLeft) a x =
      if a = 2 then -2 else 0 := by
  rw [jrCurrent_eval]
  fin_cases a <;>
    norm_num [jrBond, jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply,
      mixedLeft, xLink, axisX, axisZ, Matrix.mul_apply, onSpin, hop, pauli, linearStep,
      Complex.I_mul_I, Complex.mul_re, Complex.mul_im]

/-- Every link is in SU(2). Omitting the incoming transport changes the
balance by four even when all fields are constant in space. -/
theorem transport_required (x : Sites n) :
    divergence (jrCurrent axisZ.val 0 (fun _ _ => xLink) (fun _ => mixedLeft)) x = 0 ∧
      jrCovDiv axisZ.val 0 (fun _ _ => xLink) (fun _ => mixedLeft) x = -4 := by
  have hn (U : Links n) (X : DoubletField n) :
      jrCurrent (-axisZ.val) 0 U X = (-1 : ℝ) • jrCurrent axisZ.val 0 U X := by
    simpa using jrCurrent_linear axisZ.val axisZ.val (-1) 0 0 U X
  constructor
  · simp [divergence, diff, mixed_current]
  · simp only [jrCovDiv, flip_z, hn, Pi.smul_apply, smul_eq_mul, mixed_current]
    norm_num [Fin.sum_univ_three]

omit [∀ a, NeZero (n a)] in
/-- A centre-valued link jump, with the same left-handed spinor on both
ends. The two orientations of the third axis carry opposite currents. -/
def jump (x : Sites n) : Links n := fun _ y => if y = x then 1 else -1

def leftUp : IsoSpinor := fun i => if i = 0 then ((1, 0), (0, 0)) else 0

omit [∀ a, NeZero (n a)] in
theorem jump_valid (x : Sites n) (a : Fin 3) (y : Sites n) : IsSU2Mat (jump x a y) := by
  by_cases h : y = x <;> simp [jump, h, IsSU2Mat, Matrix.det_fin_two]

theorem jump_current (r : ℝ) (x : Sites n) (a : Fin 3) (y : Sites n) :
    jrNumberCurrent r (jump x) (fun _ => leftUp) a y =
      if a = 2 then (if y = x then 1 else -1) else 0 := by
  rw [jrNumber_eval, bondAt]
  by_cases h : y = x <;> fin_cases a <;>
    norm_num [jump, h, jrBond, jrInner, Fin.sum_univ_two, diracInner, pairInner,
      actSpinor_apply, leftUp, onSpin, hop, pauli, linearStep]

/-- At the origin of a 2×2×2 torus the number derivative is strictly
negative for all masses, Wilson parameters, Yukawa couplings and Higgs data. -/
theorem local_drain (b : Mode) (m r y : ℝ) (Φ : Scalar (fun _ => 2)) :
    2 * (jrInner leftUp (op b m r y (jump 0) Φ (fun _ => leftUp) 0)).im = -2 := by
  have hb : before 2 (0 : Sites (fun _ => 2)) ≠ 0 := by
    intro he
    have hc := congrFun he 2
    change (0 : Fin 2) - 1 = 0 at hc
    exact (by decide : (0 : Fin 2) - 1 ≠ 0) hc
  have h := number_balance (n := fun _ => 2) b m r y (jump 0) Φ (fun _ => leftUp) 0
  norm_num [divergence, diff, Fin.sum_univ_three, jump_current, hb] at h
  exact h

theorem rest_current (b : Mode) (M : Mat2) (U : Links n) (a : Fin 3) (x : Sites n) :
    jrCurrent M 0 U (fun _ => occupied b) a x = 0 := by
  rw [jrCurrent_eval, bond_zero, mul_zero, Complex.zero_re]

theorem rest_spin (b : Mode) (q : ℝ) (i : Fin 2) (x : Sites n) :
    spinH (parameters b q) (resting n b).1 i x = 0 := by
  have hz (Y : IsoSpinor) : isoActSpinor (0 : Mat2) Y = 0 := by
    funext j
    simp [actSpinor_apply]
  have hp (a : Fin 3) : pauli a 0 = 0 := by
    fin_cases a <;> simp [pauli, linearStep]
  rw [spinH, op, Pi.add_apply]
  simp [parameters, resting, linksAt, onsiteY, hz]
  funext j
  simp [jrDiracH, jrWeylKin, jrCovDiff, parallelLink, gridLink_zero, hp]

/-- Check the seven equations directly on every finite torus. -/
theorem resting_solution (b : Mode) (q : ℝ) :
    LocalSystem (parameters b q) (fun _ => resting n b) := by
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x
    exact (hasDerivAt_const t _).congr_deriv (by simp [resting, linkSpeed])
  · intro x
    exact hasDerivAt_const t _
  · intro a x
    exact (hasDerivAt_const t _).congr_deriv (by simp [resting])
  · intro i x
    exact (hasDerivAt_const t _).congr_deriv (by rw [rest_spin, smul_zero])
  · intro a x K
    refine (hasDerivAt_const t _).congr_deriv ?_
    rw [colourRHS, magnetic_flat (U := (resting n b).1.1.1) (fun _ _ => rfl)]
    simp [resting, parameters, rest_current, linkResponse, covariantDiff, trPair]
  · intro x K
    refine (hasDerivAt_const t _).congr_deriv ?_
    simp [phiRHS, resting, parameters, adjointLaplacian, covariantDiff, trPair,
      Fin.sum_univ_two, Model.y, sourceY]
  · intro a x
    refine (hasDerivAt_const t _).congr_deriv ?_
    simp [currentR, resting, parameters, jrNumberCurrent, rest_current, magnetic_zero]

/-- Conservation fixes both residuals on every solution from the datum.
This does not use a uniqueness hypothesis. -/
theorem levels_from_rest (b : Mode) (q : ℝ) {z : ℝ → World n (Fin 2)}
    (h : LocalSystem (parameters b q) z) (hv : ∀ t, valid (z t)) (h₀ : z 0 = resting n b)
    (t : ℝ) (x : Sites n) :
    gaussR (parameters b q) (z t) x = -3 * (1 + q) ∧
      trPair (gaussSU (parameters b q) (z t) x) axisZ.val = 6 := by
  rw [gaussR_conserved h t 0 x, gaussSU_conserved h hv t 0 x, h₀]
  constructor
  · simp [gaussR, resting, parameters, density_two, divergence, diff, Fin.sum_univ_two]
    ring
  · simp only [gaussSU, trPair_sub_left, trPair_smul_left, trPair_sum]
    simp only [resting, parameters, Fin.sum_univ_two, charge_minus_two]
    norm_num [covDivE, bracket, trPair]

/-- The real constraint can hold at all sites and times while the
nonabelian constraint fails at all sites and times, in either mode. -/
theorem opposite_charges_do_not_suffice (b : Mode) :
    ∃ z : ℝ → World n (Fin 2), LocalSystem (parameters b (-1)) z ∧
      (∀ t, valid (z t)) ∧ ∀ t x,
        gaussR (parameters b (-1)) (z t) x = 0 ∧ gaussSU (parameters b (-1)) (z t) x ≠ 0 := by
  have h := resting_solution (n := n) b (-1)
  have hv : ∀ _ : ℝ, valid (resting n b) := fun _ => resting_valid n b
  refine ⟨fun _ => resting n b, h, hv, fun t x => ?_⟩
  obtain ⟨hr, hc⟩ := levels_from_rest b (-1) h hv rfl t x
  refine ⟨by simpa using hr, fun hg => ?_⟩
  rw [hg] at hc
  norm_num [trPair] at hc

end Checks

end SeedCore.V5.WardU
