import SeedCore.V5.YangMills.B1RestrictColour
import SeedCore.V5.YangMills.B1RestrictTangent

/-!
# Jawne dublety i źródła poprzeczne

Używamy bieguna u = (1,0) oraz generatora σ₁ prostopadłego do σ₃.
Pierwsze dwa dublety mają zerową gęstość izospinu w każdym kierunku.
Trzeci ma zerową składową osiową i niezerową poprzeczną.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix

variable {n : Fin 3 → ℕ}

def transverse : Mat2 := !![0, 1; 1, 0]

theorem transverse_alg : IsSu2Alg transverse := by
  constructor
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [transverse, Matrix.conjTranspose_apply]
  · simp [transverse, Matrix.trace_fin_two]

theorem transverse_sq : transverse * transverse = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [transverse, Matrix.mul_apply, Fin.sum_univ_two]

theorem pole_matrix : blochHiggs pole = diag₂ 1 (-1) := by
  simpa only [frame_pole, Matrix.mul_one, Matrix.one_mul] using higgs_in_frame pole_unit

theorem transverse_axis : axis pole transverse = 0 := by
  simp [axis, colourPair, pole_matrix, transverse, diag₂, Matrix.trace_fin_two]

theorem embed_zero_link (u : SeedPair) (q : ℝ) (a : Fin 3) (x : Sites n) :
    embed u q 0 a x = 1 := by
  simp [embed, hopfRot]

/-- Dwa ortogonalne spiny w tej samej chiralności. -/
def crossed : IsoSpinor := ![((1,0),0), ((0,1),0)]

/-- Ten sam spin w przeciwnych chiralnościach z fazą i. -/
def twisted : IsoSpinor := ![((1,0),0), (0,(Complex.I,0))]

/-- Jedna obsadzona linia z niezerową odpowiedzią radialną. -/
def axialSpin : DiracSpinor := ((1,0), (Complex.I,0))

/-- Dwie identyczne linie stanu spoczynkowego. -/
def coherent : IsoSpinor := ![((1,0),(1,0)), ((1,0),(1,0))]

theorem crossed_density {K : Mat2} (hK : IsSu2Alg K) : colourDensity K crossed = 0 := by
  have he : jrInner crossed (isoActSpinor K crossed) = K.trace := by
    simp [jrInner, Fin.sum_univ_two, crossed, actSpinor_apply, diracInner, pairInner,
      Matrix.trace_fin_two]
  rw [colourDensity, he, hK.2, Complex.zero_re]

theorem twisted_density {K : Mat2} (hK : IsSu2Alg K) : colourDensity K twisted = 0 := by
  have he : jrInner twisted (isoActSpinor K twisted) = K.trace := by
    simp [jrInner, Fin.sum_univ_two, twisted, actSpinor_apply, diracInner, pairInner,
      Matrix.trace_fin_two]
    linear_combination -(K 1 1) * Complex.I_sq
  rw [colourDensity, he, hK.2, Complex.zero_re]

theorem coherent_density :
    colourDensity (blochHiggs pole) coherent = 0 ∧ colourDensity transverse coherent = 4 := by
  norm_num [colourDensity, coherent, pole_matrix, diag₂, transverse, jrInner, Fin.sum_univ_two,
    actSpinor_apply, diracInner, pairInner]

theorem crossed_axial (K : Mat2) : axialSource K crossed = 0 := by
  simp [axialSource, jrInner, Fin.sum_univ_two, crossed, actSpinor_apply, onSpin, axial,
    diracInner, pairInner]

theorem twisted_axial : axialSource transverse twisted = 2 := by
  norm_num [axialSource, jrInner, Fin.sum_univ_two, twisted, actSpinor_apply, onSpin, axial,
    transverse, diracInner, pairInner, Complex.star_def]

theorem axialSpin_expectation : (diracInner axialSpin (axial axialSpin)).re = 2 := by
  norm_num [diracInner, pairInner, axialSpin, axial, Complex.star_def]

theorem crossed_bond (r : ℝ) : jrBond r 0 transverse crossed crossed = -2 * Complex.I := by
  simp [jrBond, jrInner, Fin.sum_univ_two, actSpinor_apply, transverse, crossed,
    onSpin, hop, pauli, linearStep, diracInner, pairInner]
  ring

theorem crossed_bond_axis (r : ℝ) :
    jrBond r 2 (blochHiggs pole) crossed crossed = -2 * Complex.I := by
  simp [jrBond, jrInner, Fin.sum_univ_two, actSpinor_apply, pole_matrix, diag₂, crossed,
    onSpin, hop, pauli, linearStep, diracInner, pairInner]
  ring

theorem crossed_bond_axis_zero (r : ℝ) :
    jrBond r 0 (blochHiggs pole) crossed crossed = 0 := by
  simp [jrBond, jrInner, Fin.sum_univ_two, actSpinor_apply, pole_matrix, diag₂, crossed,
    onSpin, hop, pauli, linearStep, diracInner, pairInner]

theorem zero_right_bond (r : ℝ) (a : Fin 3) (K : Mat2) (X : IsoSpinor) :
    jrBond r a K X 0 = 0 := by
  have hz : hop r 1 a 0 = 0 := by
    simpa only [zero_smul, add_zero] using hop_linear r 1 a 0 0 0 0
  simp [jrBond, jrInner, actSpinor_apply, onSpin, hz, diracInner, pairInner]

theorem zero_left_bond (r : ℝ) (a : Fin 3) (K : Mat2) (X : IsoSpinor) :
    jrBond r a K 0 X = 0 := by simp [jrBond, jrInner, diracInner, pairInner]

variable [∀ a, NeZero (n a)]

theorem transverse_current (r q : ℝ) (x : Sites n) :
    jrCurrent transverse r (embed pole q 0) (fun _ => crossed) 0 x = 2 := by
  rw [jrCurrent_eval, embed_zero_link, Matrix.mul_one, crossed_bond]
  norm_num

/-- Przy identyczności wszystkich łączy i zerowej gęstości koloru pochodna
energii w prawdziwej wariacji SU(2) wynosi 2, niezależnie od m,r,gY,q. -/
theorem transverse_variation (m r gY q : ℝ) (x : Sites n) :
    (∀ t, IsSU2Mat (turn transverse t)) ∧
    HasDerivAt (fun t => jrEnergy m r gY
      (replaceLink (embed pole q 0) 0 x (turn transverse t * embed pole q 0 0 x))
      (fun _ => blochHiggs pole) (fun _ => crossed)) 2 0 := by
  refine ⟨turn_su2 transverse_alg transverse_sq, ?_⟩
  exact (jrEnergy_current transverse m r gY _ _ _ 0 x).congr_deriv
    (transverse_current r q x)

/-- Pole dwóch ortogonalnych spinów ograniczone do jednej warstwy. -/
def layerSpin (x : Sites n) : IsoSpinor := if x 0 = 0 then crossed else 0

theorem layer_density (x : Sites n) {K : Mat2} (hK : IsSu2Alg K) :
    colourDensity K (layerSpin x) = 0 := by
  by_cases hx : x 0 = 0
  · simpa only [layerSpin, ite_eq_left hx] using crossed_density hK
  · simp [layerSpin, hx, colourDensity, jrInner, diracInner, pairInner]

/-- Już dla A=E=0 zerowy początkowy strumień może zostać wzbudzony
przez przestrzennie zmienny prąd dubletu. -/
theorem layer_curl (h : 1 < n 0) (r q : ℝ) :
    flux (jrChargeCurrent pole r q (embed pole q 0) (layerSpin (n := n))) 2 0 0 = -2 * q := by
  have h1 : (1 : Fin (n 0)) ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt h, Fin.val_zero] at hh
    exact Nat.one_ne_zero hh
  have h0 : layerSpin (0 : Sites n) = crossed := by simp [layerSpin]
  have ha : layerSpin (after 2 (0 : Sites n)) = crossed := by simp [layerSpin, after]
  have hb : layerSpin (after 0 (0 : Sites n)) = 0 := by simp [layerSpin, after, h1]
  have hc : layerSpin (after 0 (after 2 (0 : Sites n))) = 0 := by
    simp [layerSpin, after, h1]
  simp only [flux, jrCharge_eq_axis pole_unit, Pi.smul_apply, smul_eq_mul, jrCurrent_eval,
    embed_zero_link, Matrix.mul_one, h0, ha, hb, hc, zero_left_bond, zero_right_bond,
    crossed_bond_axis, mul_zero, Complex.zero_re]
  norm_num
  ring

end SeedCore.V5.B1Restrict
