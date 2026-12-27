import SeedCore.V5.Witness.LightUMatter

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
Matrix and single-colour calculations use the same complex hopping
coefficient. The trace factor is valid for *all* matrices and therefore
detects the full SU(2) current, including the two off-axis tests.
-/

def coeff (i : Fin 2) (k : Fin 3) (z w : ℂ) : ℂ :=
  if k = 2 then -Complex.I * (pol i : ℂ) * (star z * w) else 0

theorem spin_bond (M : Mat2) (i : Fin 2) (k : Fin 3) (z w : ℂ) :
    jrBond 0 k M (spin i z) (spin i w) = trace M * coeff i k z w := by
  fin_cases i <;> fin_cases k <;>
    simp [jrBond, jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply,
      onSpin, hop, spin, pauli, linearStep, trace_fin_two, coeff, pol] <;> ring

theorem single_bond (i j : Fin 2) (k : Fin 3) (z w : ℂ) :
    mixedCoeff 0 k (spin i z j) (spin i w j) = coeff i k z w := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [mixedCoeff, diracInner, pairInner, hop, spin, pauli, linearStep, coeff, pol] <;> ring

/-- Each flavour separately has zero colour current, even with arbitrary
amplitude at the two ends of the bond and an arbitrary real potential. -/
theorem colour_zero (Q : ℝ) (A : LinkArray twoSites) (v : Site → ℂ) (i : Fin 2)
    (k : Fin 3) (x : Site) (K : Color) :
    jrCurrent K.val 0 (parallelLink Q (fun _ _ => 1) A)
      (fun y => spin i (v y)) k x = 0 := by
  rw [jrCurrent_eval, parallelLink, Matrix.mul_smul, Matrix.mul_one, spin_bond,
    trace_smul, traceless]
  simp

/-- The factor 2 accounts for both colours, which have equal velocity. -/
theorem number_double (Q : ℝ) (A : LinkArray twoSites) (θ : Plane) (i j : Fin 2)
    (k : Fin 3) (x : Site) :
    jrNumberCurrent 0 (parallelLink Q (fun _ _ => 1) A) (matter θ i) k x =
      2 * diracWilsonCurrent 0 Q A (fun y => matter θ i y j) k x := by
  have hc := weighted_link_current 1 0 Q A (fun y => matter θ i y j) k x
  rw [Complex.ofReal_one, one_mul, one_mul, ← mixedCoeff_same] at hc
  rw [jrNumberCurrent, jrCurrent_eval, Matrix.one_mul, ← hc]
  simp only [parallelLink, matter, spin_bond, single_bond, trace_smul]
  simp only [trace_fin_two, Matrix.one_apply_eq, smul_eq_mul]
  have he (u v : ℂ) :
      (Complex.I * (u * (1 + 1) * v)).re = 2 * (Complex.I * (u * v)).re := by
    rw [show Complex.I * (u * (1 + 1) * v) = 2 * (Complex.I * (u * v)) by ring]
    simp
  exact he _ _

theorem single_current (q : ℝ) (s : Reduced) (i j : Fin 2) (k : Fin 3) (x : Site) :
    diracWilsonCurrent 0 (-pol i * q) (potential s) (fun y => matter s.1 i y j) k x =
      sheet (fun y => pol i * (occupied y * Real.cos (q * s.2.1 y))) k x := by
  have hc := weighted_link_current 1 0 (-pol i * q) (potential s)
    (fun y => matter s.1 i y j) k x
  rw [Complex.ofReal_one, one_mul, one_mul, ← mixedCoeff_same] at hc
  rw [← hc]
  simp only [matter, single_bond, coeff]
  by_cases hk : k = 2
  · subst k
    simp only [after_two, amp_product]
    fin_cases i <;>
      simp [pol, gridLink, potential, sheet, fourierPhase_eq, rot,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  · simp [sheet, hk]

theorem pickedP (s : Reduced) : readP (lift s) = fun y => matter s.1 0 y 0 := rfl

theorem pickedD (s : Reduced) : readD (lift s) = fun y => matter s.1 1 y 1 := rfl

/-- At every time the current equals that of the two extracted colours.
The factor 1/2 is the matter weight in the common Hamiltonian. -/
theorem current_pair (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) (s : Reduced) :
    currentR (model l hl b q) (lift s).1 =
      q • twoSpeciesCurrent 0 q (potential s) (readD (lift s)) (readP (lift s)) := by
  funext k x
  rw [pickedD, pickedP]
  simp only [currentR, model, duo, zeroMass, Fin.sum_univ_two, linksAt, lift,
    Pi.smul_apply, smul_eq_mul, twoSpeciesCurrent]
  rw [number_double _ _ _ 0 0, number_double _ _ _ 1 1]
  simp [pol]
  ring

theorem pair_source (q : ℝ) (s : Reduced) :
    q • twoSpeciesCurrent 0 q (potential s) (readD (lift s)) (readP (lift s)) =
      sheet (source q s.2.1) := by
  funext k x
  have hd := single_current q s 1 1 k x
  have hp := single_current q s 0 0 k x
  simp [pol] at hd hp
  rw [pickedD, pickedP]
  simp only [Pi.smul_apply, smul_eq_mul, twoSpeciesCurrent, hd, hp]
  by_cases hk : k = 2 <;> simp [sheet, source, hk]
  ring

theorem jr_source (q : ℝ) (s : Reduced) :
    jrChargeCurrent pole 0 q (embed pole q (potential s))
      (join pole (readP (lift s)) (readD (lift s))) = sheet (source q s.2.1) := by
  rw [jrCharge_twoSpecies pole_unit, pair_source]

end SeedCore.V5.LightU
