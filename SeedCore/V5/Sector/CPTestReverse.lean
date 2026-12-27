import SeedCore.V5.Sector.CPTestCanonical

/-!
# Odwrócenie jednego łącza w lewym układzie odniesienia

Odwzorowanie U ↦ Uᴴ wymaga E ↦ −UᴴEU. Przy U' = −iEU w pochodnej
odwróconego pędu dokładnie kasują się oba człony kwadratowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.B1Change (delta delta_pair vel Solves vector energy)
open SeedCore.V5.B1Restrict.Regular (C11)
open Matrix
open scoped Matrix.Norms.Frobenius

namespace YMParity

def backward {U : Mat2} (h : IsUnitaryMat U) (E : Color) : Color :=
  -adj (isUnitaryMat_conjTranspose h) E

theorem backward_val {U : Mat2} (h : IsUnitaryMat U) (E : Color) :
    (backward h E).val = -(Uᴴ * E.val * U) := by
  simp only [backward,adj,Submodule.coe_neg,conjTranspose_conjTranspose]

theorem backward_twice {U : Mat2} (h : IsUnitaryMat U) (E : Color) :
    backward (isUnitaryMat_conjTranspose h) (backward h E) = E := by
  apply Subtype.ext
  rw [backward_val, backward_val, conjTranspose_conjTranspose, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, Matrix.one_mul,
    Matrix.mul_assoc, h.2, Matrix.mul_one]

theorem backward_pair {U : Mat2} (h : IsUnitaryMat U) (E F : Color) :
    trPair (backward h E).val (backward h F).val = trPair E.val F.val := by
  have hn (A B : Mat2) : trPair (-A) (-B) = trPair A B := by rw [trPair,neg_mul_neg,trPair]
  rw [backward, backward, Submodule.coe_neg, Submodule.coe_neg, hn]
  exact trPair_conjugate (isUnitaryMat_conjTranspose h) _ _

theorem backward_speed {U : Mat2} (h : IsUnitaryMat U) (E : Color) :
    linkSpeed Uᴴ (backward h E) = (linkSpeed U E)ᴴ := by
  rw [linkSpeed, backward_val, Matrix.neg_mul, Matrix.mul_assoc _ U Uᴴ, h.2, Matrix.mul_one,
    linkSpeed, conjTranspose_smul, conjTranspose_mul, herm]
  simp

theorem backward_rate {U : ℝ → Mat2} {E : ℝ → Color} {F : Color} {t : ℝ}
    (hu : ∀ s, IsUnitaryMat (U s)) (hd : HasDerivAt U (linkSpeed (U t) (E t)) t)
    (he : HasDerivAt E F t) :
    HasDerivAt (fun s => backward (hu s) (E s)) (backward (hu t) F) t := by
  apply color_deriv_iff.mpr
  simp only [backward_val]
  have ha : HasDerivAt (fun s => (U s)ᴴ) (linkSpeed (U t) (E t))ᴴ t := hd.star
  refine ((ha.mul (color_deriv_iff.mp he)).mul hd).neg.congr_deriv ?_
  simp only [Pi.mul_apply, linkSpeed, conjTranspose_smul, conjTranspose_mul, herm, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]
  rw [neg_smul]
  abel

def beta (X : IsoSpinor) : IsoSpinor := onSpin betaSpin X

theorem beta_twice (X : IsoSpinor) : beta (beta X) = X := rfl

theorem beta_add (X Y : IsoSpinor) : beta (X+Y) = beta X + beta Y := rfl

theorem beta_smul (c : ℂ) (X : IsoSpinor) : beta (c • X) = c • beta X := rfl

theorem beta_act (M : Mat2) (X : IsoSpinor) :
    beta (isoActSpinor M X) = isoActSpinor M (beta X) := onSpin_comm betaSpin_linear _ _

theorem beta_inner (X Y : IsoSpinor) : jrInner (beta X) (beta Y) = jrInner X Y := by
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact add_comm _ _

theorem beta_hop (r s : ℝ) (a : Fin 3) (X : IsoSpinor) :
    beta (onSpin (hop r s a) X) = onSpin (hop r (-s) a) (beta X) := by
  funext i
  simp only [beta,onSpin,betaSpin,hop,Complex.ofReal_neg,neg_neg]

theorem beta_axial (X : IsoSpinor) :
    beta (onSpin axial X) = -onSpin axial (beta X) := by
  funext i
  apply Prod.ext <;> simp [beta,onSpin,betaSpin,axial]

theorem beta_onsite (m r g σ : ℝ) (hg : g*σ = -g) (Φ : Color) (X : IsoSpinor) :
    onsite m r g (σ • Φ).val (beta X) = beta (onsite m r g Φ.val X) := by
  have he : (g : ℂ) * (σ : ℂ) = -(g : ℂ) := by exact_mod_cast hg
  have hn (M : Mat2) (Y : IsoSpinor) : isoActSpinor M (-Y) = -isoActSpinor M Y :=
    map_neg (isoTensor M) Y
  simp only [onsite,beta_add,beta_smul,beta_act,beta_axial,hn,Submodule.coe_smul,
    ← Complex.coe_smul,actSpinor_smul,smul_smul,he,neg_smul,smul_neg]
  rfl

end YMParity
end SeedCore.V5.CPTest
