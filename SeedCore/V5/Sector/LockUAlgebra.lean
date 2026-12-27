import SeedCore.V5.Unification.UniData
import SeedCore.V5.Unification.UniFlavour
import SeedCore.V5.YangMills.B1YMTilt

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
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.LockU

/-! Two colour–flavour reflections.  For adjoint variables the genuine
SU(2) gauge matrices iσ and the Pauli matrices have identical actions.
On each fundamental the colour matrix includes the compensating phase.
The second reflection exchanges equal-charge flavours of opposite orientation. -/

inductive Mirror where
  | z
  | x
  deriving DecidableEq

def sigma : Mirror → Color
  | .z => Tilt.axisZ
  | .x => Tilt.axisX

def parity : Mirror → ℝ
  | .z => 1
  | .x => -1

theorem parity_sq (k : Mirror) : parity k * parity k = 1 := by
  cases k <;> simp [parity]

def flipIndex (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0

theorem flip_twice (j : Fin 2) : flipIndex (flipIndex j) = j := by
  fin_cases j <;> rfl

theorem flip_pol (j : Fin 2) : pol (flipIndex j) = -pol j := by
  fin_cases j <;> simp [pol, flipIndex]

def flavour : Mirror → Equiv.Perm Four
  | .z => Equiv.refl _
  | .x => {
      toFun := fun i => (i.1, flipIndex i.2)
      invFun := fun i => (i.1, flipIndex i.2)
      left_inv := fun i => Prod.ext rfl (flip_twice i.2)
      right_inv := fun i => Prod.ext rfl (flip_twice i.2) }

theorem flavour_twice (k : Mirror) (i : Four) : flavour k (flavour k i) = i := by
  cases k
  · rfl
  · exact Prod.ext rfl (flip_twice i.2)

theorem flavour_Q (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ) (i : Four) :
    (quartet c b q).Q (flavour k i) = (quartet c b q).Q i := by
  cases k <;> rfl

theorem flavour_y (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ) (i : Four) :
    (quartet c b q).y (flavour k i) = (quartet c b q).y i * parity k := by
  cases k
  · exact (mul_one _).symm
  · change c.gY * (pol i.1 * pol (flipIndex i.2)) = c.gY * (pol i.1 * pol i.2) * (-1)
    rw [flip_pol]
    ring

theorem sigma_sq (k : Mirror) : (sigma k).val * (sigma k).val = 1 := by
  cases k
  · exact Tilt.axisZ_sq
  · exact Tilt.axisX_sq

theorem sigma_unitary (k : Mirror) : IsUnitaryMat (sigma k).val :=
  ⟨by rw [herm, sigma_sq], by rw [herm, sigma_sq]⟩

/-- Adjoint action on the ambient matrix space, including nonunitary links. -/
def rotate (k : Mirror) (M : Mat2) : Mat2 := (sigma k).val * M * (sigma k).valᴴ

def rotateC (k : Mirror) : Color →L[ℝ] Color := adjMap (sigma_unitary k)

def rotateH (k : Mirror) : Color →L[ℝ] Color := parity k • rotateC k

theorem rotateC_val (k : Mirror) (K : Color) : (rotateC k K).val = rotate k K.val := rfl

theorem rotateH_apply (k : Mirror) (K : Color) : rotateH k K = parity k • rotateC k K := rfl

theorem rotate_twice (k : Mirror) (M : Mat2) : rotate k (rotate k M) = M := by
  rw [rotate, rotate, herm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sigma_sq, Matrix.one_mul,
    Matrix.mul_assoc, sigma_sq, Matrix.mul_one]

theorem rotateC_twice (k : Mirror) (K : Color) : rotateC k (rotateC k K) = K :=
  Subtype.ext (rotate_twice k K.val)

theorem rotateH_twice (k : Mirror) (K : Color) : rotateH k (rotateH k K) = K := by
  rw [rotateH_apply, rotateH_apply, map_smul, rotateC_twice, smul_smul, parity_sq, one_smul]

theorem rotate_one (k : Mirror) : rotate k 1 = 1 := by
  rw [rotate, Matrix.mul_one, (sigma_unitary k).2]

theorem rotate_scalar (k : Mirror) (z : ℂ) : rotate k (z • (1 : Mat2)) = z • (1 : Mat2) := by
  rw [rotate, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (sigma_unitary k).2]

theorem rotate_pole (k : Mirror) : rotateC k (fromSeed pole) = parity k • fromSeed pole := by
  rw [← Tilt.axisZ_seed]
  apply Subtype.ext
  rw [rotateC_val, rotate, herm, Submodule.coe_smul]
  cases k
  · simp only [sigma, parity, Tilt.axisZ_sq, Matrix.one_mul, one_smul]
  · simp only [sigma, parity, Tilt.axes_anti, Matrix.neg_mul, Matrix.mul_assoc,
      Tilt.axisX_sq, Matrix.mul_one, neg_one_smul]

theorem rotateH_axis (k : Mirror) (u : ℝ) :
    rotateH k (u • fromSeed pole) = u • fromSeed pole := by
  rw [map_smul, rotateH_apply, rotate_pole, smul_smul (parity k), parity_sq, one_smul]

/-- Lift used for the Wilson and covariant gradient terms. -/
def liftGauge (n : Fin 3 → ℕ) (k : Mirror) : Gauge n :=
  ⟨fun _ => Complex.I • (sigma k).val, fun _ => Tilt.group_axis (sigma_sq k)⟩

theorem lift_rotate (k : Mirror) (M : Mat2) :
    (Complex.I • (sigma k).val) * M * (Complex.I • (sigma k).val)ᴴ = rotate k M := by
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rfl

/-- The extra phase is −i times the corresponding real sign relative to iσ. -/
def spinMat : Mirror → Four → Mat2
  | .z, i => (pol i.2 : ℂ) • (sigma .z).val
  | .x, _ => (sigma .x).val

theorem spinMat_choice (k : Mirror) (i : Four) :
    spinMat k i = (sigma k).val ∨ spinMat k i = -(sigma k).val := by
  cases k
  · by_cases hi : i.2 = 0 <;> simp [spinMat, pol, hi]
  · exact Or.inl rfl

theorem spinMat_unitary (k : Mirror) (i : Four) : IsUnitaryMat (spinMat k i) := by
  rcases spinMat_choice k i with h|h
  · rw [h]; exact sigma_unitary k
  · rw [h]
    constructor <;> simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, herm, sigma_sq]

theorem spinMat_rotate (k : Mirror) (i : Four) (M : Mat2) :
    spinMat k i * M * (spinMat k i)ᴴ = rotate k M := by
  rcases spinMat_choice k i with h|h
  · rw [h]; rfl
  · simp only [h, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, rotate]

theorem spinMat_sq (k : Mirror) (i : Four) :
    spinMat k i * spinMat k (flavour k i) = 1 := by
  have he : spinMat k (flavour k i) = spinMat k i := by cases k <;> rfl
  rw [he]
  rcases spinMat_choice k i with h|h
  · rw [h, sigma_sq]
  · rw [h, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sigma_sq]

theorem spinMat_z (i : Four) (X : IsoSpinor) (j : Fin 2) :
    isoActSpinor (spinMat .z i) X j = if j = i.2 then X j else -X j := by
  rcases i with ⟨a,d⟩
  fin_cases d <;> fin_cases j <;>
    simp [spinMat, sigma, Tilt.axisZ, pol, actSpinor_apply]

theorem spinMat_x (i : Four) (X : IsoSpinor) (j : Fin 2) :
    isoActSpinor (spinMat .x i) X j = X (flipIndex j) := by
  fin_cases j <;> simp [spinMat, sigma, Tilt.axisX, actSpinor_apply, flipIndex]

end SeedCore.V5.LockU
