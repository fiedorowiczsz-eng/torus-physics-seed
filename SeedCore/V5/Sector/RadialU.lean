import SeedCore.V5.Sector.RadialUSpin
import SeedCore.V5.Sector.RadialUBoson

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

/-! The seven unreduced local equations on a locked path are equivalent
to the six scalar and spin equations. All colour probes are tested in the
reverse implication, not only the pole. -/

variable {n : Fin 3 → ℕ}

theorem radial_pair_deriv_iff (φ : ℝ → Sites n → ℝ) (x : Sites n) (v t : ℝ) :
    (∀ K : Color, HasDerivAt (fun s => trPair (radialField (φ s) x).val K.val)
      (v * trPair (fromSeed pole).val K.val) t) ↔ HasDerivAt (fun s => φ s x) v t := by
  simp only [radial_pair]
  constructor
  · intro h
    simpa only [pole_pair, mul_one] using h (fromSeed pole)
  · intro h K
    exact h.mul_const _

theorem radial_deriv_iff (φ : ℝ → Sites n → ℝ) (x : Sites n) (v t : ℝ) :
    HasDerivAt (fun s => radialField (φ s) x) (v • fromSeed pole) t ↔
      HasDerivAt (fun s => φ s x) v t := by
  rw [trPair_deriv_iff]
  simp only [Submodule.coe_smul, trPair_smul_left]
  exact radial_pair_deriv_iff φ x v t

variable [∀ a, NeZero (n a)]
variable (c : Couplings) (b : Mode) (q : ℝ) (P D : ℝ → DiracField n)
  (A E : ℝ → LinkArray n) (φ πh : ℝ → Sites n → ℝ)

theorem spin_deriv_iff (t : ℝ) (x : Sites n) :
    (∀ i, HasDerivAt (fun s => lockSpin (P s) (D s) i x)
      ((-Complex.I) • spinH (quartet c b q)
        (lock (P t) (D t) (A t) (E t) (φ t) (πh t)).1 i x) t) ↔
    HasDerivAt (fun s => P s x)
      ((-Complex.I) • radialDW b c.m c.r c.gY (-q) (A t) (φ t) (P t) x) t ∧
    HasDerivAt (fun s => D s x)
      ((-Complex.I) • radialDW b c.m c.r (-c.gY) q (A t) (φ t) (D t) x) t := by
  constructor
  · intro h
    have hp := h (0,0)
    have hd := h (1,0)
    simp only [lockSpin_P, copyField, spinH_P, ← copySpin_smul, copySpin_deriv_iff] at hp
    simp only [lockSpin_D, copyField, spinH_D, ← copySpin_smul, copySpin_deriv_iff] at hd
    exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩ ⟨i, j⟩
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
    · simp only [lockSpin_P, copyField, spinH_P, ← copySpin_smul, copySpin_deriv_iff]
      exact hp
    · simp only [lockSpin_D, copyField, spinH_D, ← copySpin_smul, copySpin_deriv_iff]
      exact hd

/-- Exact reduction for arbitrary real q, m, r, gY, every allowed lattice
and either mass operator. No time evolution or regularity is assumed in
advance, and there is no condition on the curl of A. -/
theorem local_lock_iff :
    LocalSystem (quartet c b q)
      (fun t => lock (P t) (D t) (A t) (E t) (φ t) (πh t)) ↔
    RadialSystem c b q P D A E φ πh := by
  constructor
  · intro h
    have hspin (t : ℝ) (x : Sites n) :=
      (spin_deriv_iff c b q P D A E φ πh t x).mp (fun i => (h t).2.2.2.1 i x)
    refine ⟨⟨fun t x => (hspin t x).1, fun t x => (hspin t x).2,
      fun t => (h t).2.2.1, ?_⟩, ?_, ?_⟩
    · intro t a x
      have he := (h t).2.2.2.2.2.2 a x
      rw [currentR_lock] at he
      exact he
    · intro t x
      exact (radial_deriv_iff φ x (πh t x) t).mp ((h t).2.1 x)
    · intro t x
      refine (radial_pair_deriv_iff πh x _ t).mp fun K => ?_
      have hk := (h t).2.2.2.2.2.1 x K
      rw [phiRHS_lock] at hk
      exact hk
  · rintro ⟨⟨hp,hd,ha,he⟩,hf,hk⟩ t
    refine ⟨?_, fun x => (radial_deriv_iff φ x (πh t x) t).mpr (hf t x),
      ha t, ?_, ?_, ?_, ?_⟩
    · intro a x
      change HasDerivAt (fun _ : ℝ => (1 : Mat2)) (linkSpeed 1 0) t
      simp only [linkSpeed, Submodule.coe_zero, Matrix.zero_mul, smul_zero]
      exact hasDerivAt_const _ _
    · intro i x
      exact (spin_deriv_iff c b q P D A E φ πh t x).mpr ⟨hp t x, hd t x⟩ i
    · intro a x K
      rw [colourRHS_lock]
      exact hasDerivAt_const t (trPair (0 : Mat2) K.val)
    · intro x K
      rw [phiRHS_lock]
      exact (radial_pair_deriv_iff πh x _ t).mpr (hk t x) K
    · intro a x
      rw [currentR_lock]
      exact he t a x

/-- Hook for the unrestricted Hamiltonian once its local calibration is supplied. -/
theorem motion_lock_iff (hc : Calibrated (quartet c b q) n) :
    Motion (quartet c b q)
      (fun t => lock (P t) (D t) (A t) (E t) (φ t) (πh t)) ↔
    RadialSystem c b q P D A E φ πh :=
  (local_iff hc _).symm.trans (local_lock_iff c b q P D A E φ πh)

end SeedCore.V5.RadialU
