import SeedCore.V5.Sector.RadialUCopy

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

/-! The two flavour copies cancel in colour charge and colour current.
In the scalar force the two sign reversals compensate each other, so
the copies add. The factor 1/2 removes the multiplicity in both the
scalar force and the abelian current. -/

variable {n : Fin 3 → ℕ}

theorem sum_four {M : Type*} [AddCommMonoid M] (f : Four → M) :
    ∑ i, f i = (f (0,0) + f (0,1)) + (f (1,0) + f (1,1)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

theorem charge_copy (j : Fin 2) (p : DiracSpinor) (K : Color) :
    trPair (charge (copySpin j p)).val K.val =
      -(pol j * trPair (fromSeed pole).val K.val * diracDensity p) := by
  rw [charge_pair, copySpin_matrix, colour_diag, diracInner_self, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem charges_cancel (p : DiracSpinor) :
    (charge (copySpin 0 p)).val + (charge (copySpin 1 p)).val = 0 := by
  have he : charge (copySpin 0 p) + charge (copySpin 1 p) = 0 := by
    apply color_ext
    intro K
    rw [Submodule.coe_add, trPair_add_left, charge_copy, charge_copy]
    simp [pol, trPair]
  exact congrArg Subtype.val he

theorem charges_lock (P D : DiracField n) (x : Sites n) :
    ∑ i, (charge (lockSpin P D i x)).val = 0 := by
  simp only [sum_four, lockSpin_P, lockSpin_D, copyField, charges_cancel, add_zero]

theorem sourceY_copy (b : Mode) (g : ℝ) (j : Fin 2) (p : DiracSpinor) (K : Color) :
    sourceY b (g * pol j) (copySpin j p) K =
      g * moment b p * trPair (fromSeed pole).val K.val := by
  rw [sourceY, copySpin_onSpin (massOp_linear b), copySpin_matrix, colour_diag,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, moment]
  calc
    _ = g * (diracInner p (massOp b p)).re * trPair (fromSeed pole).val K.val *
        (pol j * pol j) := by ring
    _ = _ := by rw [pol_square, mul_one]

theorem source_lock (c : Couplings) (b : Mode) (q : ℝ) (P D : DiracField n)
    (x : Sites n) (K : Color) :
    (quartet c b q).weight * ∑ i,
      sourceY b ((quartet c b q).y i) (lockSpin P D i x) K =
      source c b (P x) (D x) * trPair (fromSeed pole).val K.val := by
  have hp (j : Fin 2) : (quartet c b q).y (0,j) = c.gY * pol j := by
    simp [Model.y, quartet, pol]
  have hd (j : Fin 2) : (quartet c b q).y (1,j) = -c.gY * pol j := by
    simp [Model.y, quartet, pol]
  rw [sum_four]
  have hw : (quartet c b q).weight = 1 / 2 := rfl
  simp only [hw, hp, hd, lockSpin_P, lockSpin_D, copyField, sourceY_copy, source]
  ring

variable [∀ a, NeZero (n a)]

theorem bond_copy (r : ℝ) (M : Mat2) (j : Fin 2) (P : DiracField n)
    (a : Fin 3) (x : Sites n) :
    jrBond r a M (copyField j P x) (copyField j P (after a x)) = M j j * linkCoeff r P a x := by
  simp only [jrBond, copyField, copySpin_onSpin (hop_linear _ _ _), copySpin_matrix]
  exact congrArg (M j j * ·) (mixedCoeff_same r a P x)

theorem current_copy (r e k : ℝ) (A : LinkArray n) (j : Fin 2) (P : DiracField n)
    (M : Mat2) (hM : M j j = (k : ℂ)) (a : Fin 3) (x : Sites n) :
    jrCurrent M r (parallelLink e (fun _ _ => 1) A) (copyField j P) a x =
      k * diracWilsonCurrent r e A P a x := by
  rw [jrCurrent_eval, bond_copy, parallelLink, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul, hM, mul_comm (star _), weighted_link_current]

theorem number_current_copy (r e : ℝ) (A : LinkArray n) (j : Fin 2) (P : DiracField n)
    (a : Fin 3) (x : Sites n) :
    jrNumberCurrent r (parallelLink e (fun _ _ => 1) A) (copyField j P) a x =
      diracWilsonCurrent r e A P a x := by
  rw [jrNumberCurrent, current_copy r e 1 A j P 1 (by simp), one_mul]

theorem colour_current_copy (r e : ℝ) (A : LinkArray n) (j : Fin 2) (P : DiracField n)
    (K : Color) (a : Fin 3) (x : Sites n) :
    jrCurrent K.val r (parallelLink e (fun _ _ => 1) A) (copyField j P) a x =
      pol j * trPair (fromSeed pole).val K.val * diracWilsonCurrent r e A P a x :=
  current_copy r e _ A j P _ (colour_diag K j) a x

variable (c : Couplings) (b : Mode) (q : ℝ)
  (P D : DiracField n) (A E : LinkArray n) (φ πh : Sites n → ℝ)

theorem colour_current_lock (a : Fin 3) (x : Sites n) (K : Color) :
    ∑ i, jrCurrent K.val c.r (linksAt (quartet c b q) (lock P D A E φ πh).1 i)
      (lockSpin P D i) a x = 0 := by
  rw [sum_four]
  simp only [linksAt, lock, lockSpin_P, lockSpin_D, colour_current_copy, quartet]
  simp [pol]

theorem currentR_lock (a : Fin 3) (x : Sites n) :
    currentR (quartet c b q) (lock P D A E φ πh).1 a x =
      q * twoSpeciesCurrent c.r q A D P a x := by
  rw [currentR, sum_four]
  simp only [linksAt, lock, lockSpin_P, lockSpin_D, number_current_copy, quartet,
    twoSpeciesCurrent]
  norm_num [pol]
  ring

end SeedCore.V5.RadialU
