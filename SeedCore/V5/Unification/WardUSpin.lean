import SeedCore.V5.Unification.UniData
import SeedCore.V5.Unification.UniLocal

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
Single-flavour Ward identities at a fixed configuration. We use the JR
hopping operator at zero Yukawa coupling, and calculate the entire onsite
contribution for the two choices of spin matrix. The convention for colour
charge is minus the observable, as in B1YM.charge_pair.
-/

theorem mass_tensor_adjoint (b : Mode) (M : Mat2) (X Y : IsoSpinor) :
    star (jrInner X (isoActSpinor M (onSpin (massOp b) Y))) =
      jrInner Y (isoActSpinor Mᴴ (onSpin (massOp b) X)) := by
  cases b with
  | chiral => exact jrInner_tensor_adj axial_linear axial_hermitian M X Y
  | scalar => exact jrInner_tensor_adj betaSpin_linear betaSpin_hermitian M X Y

/-- Neither Hermitian mass block can create number at a site. -/
theorem onsiteY_im_zero (b : Mode) (y : ℝ) (Φ : Color) (X : IsoSpinor) :
    (jrInner X (onsiteY b y Φ X)).im = 0 := by
  have ha := mass_tensor_adjoint b Φ.val X X
  rw [herm] at ha
  have hi := congrArg Complex.im ha
  rw [Complex.star_def, Complex.conj_im] at hi
  rw [onsiteY, jrInner_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  exact mul_eq_zero_of_right _ (by linarith)

/-- The torque on the colour observable has the opposite sign from the
source tested against i[K,Φ]. No commutation of K and Φ is assumed. -/
theorem onsiteY_torque (b : Mode) (y : ℝ) (Φ K : Color) (X : IsoSpinor) :
    2 * (jrInner (isoActSpinor K.val X) (onsiteY b y Φ X)).im =
      -sourceY b y X (bracket K Φ) := by
  have ha := mass_tensor_adjoint b (K.val * Φ.val) X X
  rw [conjTranspose_mul, herm, herm] at ha
  have hi := congrArg Complex.im ha
  rw [Complex.star_def, Complex.conj_im] at hi
  have hleft (Y : IsoSpinor) :
      jrInner (isoActSpinor K.val X) Y = jrInner X (isoActSpinor K.val Y) := by
    rw [jrInner_adj, herm]
  rw [onsiteY, jrInner_smul, hleft, ← actSpinor_mul, sourceY, bracket]
  dsimp only
  rw [actSpinor_smul, jrInner_smul, sub_eq_add_neg, ← neg_one_smul ℂ (Φ.val * K.val),
    actSpinor_add, actSpinor_smul, jrInner_add, jrInner_smul, neg_one_mul]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.neg_im]
  linear_combination -y * hi

variable {ι : Type} {n : Fin 3 → ℕ}

/-- The scalar phase disappears exactly in the conjugation of the generator.
This step is valid even for nonunitary background matrices. -/
theorem linksAt_transport (d : Model ι) (w : Config n ι) (i : ι) (a : Fin 3)
    (x : Sites n) (K : Mat2) :
    linksAt d w i a x * K * (linksAt d w i a x)ᴴ =
      w.1.1 a x * K * (w.1.1 a x)ᴴ := by
  simp only [linksAt, parallelLink, conjTranspose_smul, star_star, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm (gridLink _ _ _ _), gridLink_unit, one_smul]

theorem linksAt_unitary (d : Model ι) (w : Config n ι) (i : ι)
    (hu : ∀ a x, IsUnitaryMat (w.1.1 a x)) (a : Fin 3) (x : Sites n) :
    IsUnitaryMat (linksAt d w i a x) := by
  constructor
  · rw [linksAt, parallelLink, conjTranspose_smul, star_star, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, gridLink_unit, one_smul, (hu a x).1]
  · simpa only [Matrix.mul_one, (hu a x).2] using linksAt_transport d w i a x 1

variable [∀ a, NeZero (n a)]

theorem number_balance (b : Mode) (m r y : ℝ) (U : Links n) (Φ : Scalar n)
    (X : DoubletField n) (x : Sites n) :
    2 * (jrInner (X x) (op b m r y U Φ X x)).im =
      -divergence (jrNumberCurrent r U X) x := by
  rw [op, Pi.add_apply, jrInner_add, Complex.add_im, onsiteY_im_zero, add_zero]
  exact eq_neg_of_add_eq_zero_left
    (jrNumber_continuity m r 0 U (asMatrices Φ) (fun z => herm (Φ z)) X x)

/-- A sitewise identity for arbitrary unitary links, including the product
links. The covariant divergence uses a transported incoming generator. -/
theorem colour_balance (b : Mode) (m r y : ℝ) (U : Links n)
    (hu : ∀ a x, IsUnitaryMat (U a x)) (Φ : Scalar n) (X : DoubletField n)
    (x : Sites n) (K : Color) :
    -(2 * (jrInner (isoActSpinor K.val (X x)) (op b m r y U Φ X x)).im) =
      jrCovDiv K.val r U X x + sourceY b y (X x) (bracket K (Φ x)) := by
  have hw := jrCurrent_ward (herm K) m r 0 U hu (asMatrices Φ) (fun z => herm (Φ z)) X x
  rw [zero_mul] at hw
  rw [op, Pi.add_apply, jrInner_add, Complex.add_im, mul_add, onsiteY_torque,
    eq_neg_of_add_eq_zero_left hw, ← neg_add, neg_neg]

end SeedCore.V5.WardU
