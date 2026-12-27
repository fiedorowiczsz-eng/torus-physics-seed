import SeedCore.V5.Unification.UniData
import SeedCore.V5.YangMills.B1RestrictColour

/-!
# Inwolucja łącząca kolor i chiralność

Rachunek jest punktowy. Nie nakładamy warunków na macierz transportu.
Obie macierze masowe antykomutują z diag(+1,−1) na składnikach Weyla.
-/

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
namespace SeedCore.V5.SpinU

/-- Macierz σ₃ w ramie bieguna. -/
def Z : Mat2 := blochHiggs pole

theorem Z_matrix : Z = diag₂ 1 (-1) := by
  simpa only [Z, frame_pole, Matrix.mul_one, Matrix.one_mul] using higgs_in_frame pole_unit

theorem Z_herm : Zᴴ = Z := blochHiggs_hermitian pole

theorem Z_sq : Z * Z = 1 := SeedCore.V5.B1Restrict.axis_square pole_unit

theorem Z_unitary : IsUnitaryMat Z := by
  rw [IsUnitaryMat, Z_herm, Z_sq]
  exact ⟨rfl,rfl⟩

/-- Sprzężenie przez σ₃. W reprezentacji dołączonej to samo działanie
daje element iσ₃ o wyznaczniku jeden. -/
def reflect (M : Mat2) : Mat2 := Z * M * Zᴴ

def reflectC : Color →L[ℝ] Color := adjMap Z_unitary

theorem reflectC_val (K : Color) : (reflectC K).val = reflect K.val := rfl

theorem reflect_one : reflect 1 = 1 := by rw [reflect, Matrix.mul_one, Z_unitary.2]

theorem reflect_mul (A B : Mat2) : reflect (A * B) = reflect A * reflect B :=
  (conjugate_product Z_unitary A B).symm

theorem reflect_dagger (M : Mat2) : reflect Mᴴ = (reflect M)ᴴ :=
  (conjugate_dagger Z Z M).symm

theorem reflect_smul (c : ℂ) (A : Mat2) : reflect (c • A) = c • reflect A := by
  rw [reflect, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem reflect_sq (M : Mat2) : reflect (reflect M) = M := by
  simp only [reflect, Z_herm, Matrix.mul_assoc, Z_sq, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Z_sq, Matrix.one_mul]

theorem reflectC_sq (K : Color) : reflectC (reflectC K) = K :=
  Subtype.ext (reflect_sq K.val)

theorem reflect_pair (A B : Mat2) : trPair (reflect A) (reflect B) = trPair A B :=
  trPair_conjugate Z_unitary A B

theorem reflect_speed (M : Mat2) (K : Color) :
    linkSpeed (reflect M) (reflectC K) = reflect (linkSpeed M K) :=
  linkSpeed_gauge Z_unitary Z M K

/-- To jest znak dwóch składników Weyla. Operator `axial` w SEED
jest inną macierzą, która zamienia te dwa składniki. -/
def chir (p : DiracSpinor) : DiracSpinor := (p.1, -p.2)

theorem chir_linear : SpinLinear chir := by
  intro c d p q
  simp [chir, smul_neg, add_comm]

theorem chir_sq (p : DiracSpinor) : chir (chir p) = p := by simp [chir]

theorem chir_inner (p q : DiracSpinor) :
    diracInner (chir p) (chir q) = diracInner p q := by
  simp [diracInner, chir, pairInner]

/-- Inwolucja na jednym dublecie w węźle. Nie zamienia smaków. -/
def twist : IsoSpinor →L[ℝ] IsoSpinor := (isoTensor Z).comp (spinMap chir_linear)

theorem twist_apply (X : IsoSpinor) : twist X = isoActSpinor Z (onSpin chir X) := rfl

theorem twist_zero (X : IsoSpinor) : twist X 0 = chir (X 0) := by
  simp [twist_apply, Z_matrix, actSpinor_apply, diag₂, onSpin]

theorem twist_one (X : IsoSpinor) : twist X 1 = -chir (X 1) := by
  simp [twist_apply, Z_matrix, actSpinor_apply, diag₂, onSpin]

theorem twist_sq (X : IsoSpinor) : twist (twist X) = X := by
  rw [twist_apply, twist_apply, onSpin_comm chir_linear, ← actSpinor_mul, Z_sq,
    actSpinor_one]
  exact funext fun _ => chir_sq _

theorem twist_smul (c : ℂ) (X : IsoSpinor) : twist (c • X) = c • twist X := by
  have h : onSpin chir (c • X) = c • onSpin chir X := by
    funext j
    simp [onSpin, chir, smul_neg]
  rw [twist_apply, h, isoAct_complex, twist_apply]

theorem twist_inner (X Y : IsoSpinor) : jrInner (twist X) (twist Y) = jrInner X Y := by
  rw [twist_apply, twist_apply, jrInner_unitary Z_unitary]
  simp only [jrInner, onSpin, chir_inner]

theorem twist_density (X : IsoSpinor) : jrDensity (twist X) = jrDensity X := by
  apply Complex.ofReal_injective
  rw [← jrInner_self, ← jrInner_self, twist_inner]

theorem twist_act (M : Mat2) (X : IsoSpinor) :
    isoActSpinor (reflect M) (twist X) = twist (isoActSpinor M X) := by
  rw [twist_apply, twist_apply, onSpin_comm chir_linear, ← actSpinor_mul,
    reflect, Matrix.mul_assoc _ Zᴴ Z, Z_unitary.1, Matrix.mul_one, actSpinor_mul]

theorem twist_charge (X : IsoSpinor) : charge (twist X) = reflectC (charge X) := by
  apply color_ext
  intro K
  obtain ⟨L, rfl⟩ := Function.Involutive.surjective reflectC_sq K
  rw [charge_pair, reflectC_val, twist_act, twist_inner, reflectC_val, reflect_pair, charge_pair]

/-- Współczynnik Wilsona zmienia znak wraz z masą. -/
theorem chir_hop (r s : ℝ) (a : Fin 3) (p : DiracSpinor) :
    hop (-r) s a (chir p) = chir (hop r s a p) := by
  simp [hop, chir, pauli_neg, smul_neg, neg_smul, sub_eq_add_neg, add_comm]

theorem twist_hop (r s : ℝ) (a : Fin 3) (X : IsoSpinor) :
    onSpin (hop (-r) s a) (twist X) = twist (onSpin (hop r s a) X) := by
  rw [twist_apply, onSpin_comm (hop_linear _ _ _), twist_apply]
  exact congrArg (isoActSpinor Z) (funext fun _ => chir_hop _ _ _ _)

theorem twist_bond (r : ℝ) (a : Fin 3) (M : Mat2) (X Y : IsoSpinor) :
    jrBond (-r) a (reflect M) (twist X) (twist Y) = jrBond r a M X Y := by
  rw [jrBond, twist_hop, twist_act, twist_inner]
  rfl

theorem chir_mass (b : Mode) (p : DiracSpinor) :
    massOp b (chir p) = -chir (massOp b p) := by
  cases b <;> simp [massOp, chir, axial, betaSpin, smul_neg]

theorem twist_mass (b : Mode) (X : IsoSpinor) :
    onSpin (massOp b) (twist X) = -twist (onSpin (massOp b) X) := by
  have h : SpinLinear (massOp b) := by
    cases b
    · exact axial_linear
    · exact betaSpin_linear
  have hm : onSpin (massOp b) (onSpin chir X) = -onSpin chir (onSpin (massOp b) X) :=
    funext fun _ => chir_mass b _
  rw [twist_apply, onSpin_comm h, hm, twist_apply]
  exact map_neg (isoTensor Z) _

theorem twist_onsiteY (b : Mode) (y : ℝ) (K : Color) (X : IsoSpinor) :
    onsiteY b (-y) (reflectC K) (twist X) = twist (onsiteY b y K X) := by
  have hn (A : Mat2) (V : IsoSpinor) : isoActSpinor A (-V) = -isoActSpinor A V :=
    map_neg (isoTensor A) _
  rw [onsiteY, twist_mass, hn, reflectC_val, twist_act, Complex.ofReal_neg, neg_smul,
    smul_neg, neg_neg, onsiteY, twist_smul]

theorem twist_sourceY (b : Mode) (y : ℝ) (X : IsoSpinor) (K : Color) :
    sourceY b y (twist X) (reflectC K) = -sourceY b y X K := by
  rw [sourceY, twist_mass, ← neg_one_smul ℂ, isoAct_complex, reflectC_val, twist_act,
    jrInner_smul, twist_inner, neg_one_mul, Complex.neg_re, mul_neg]
  rfl

end SeedCore.V5.SpinU
