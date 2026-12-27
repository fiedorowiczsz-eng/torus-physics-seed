import SeedCore.V5.YangMills.B1YMColor

set_option autoImplicit false
set_option maxHeartbeats 170000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Ruch po grupie SU(2). Definicja prędkości ma sens w całej
przestrzeni macierzy. Stałość UᴴU i wyznacznika wynika z równania. -/

theorem subspace_deriv_iff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (S : Submodule ℝ X)
    {f : ℝ → S} {v : S} {t : ℝ} :
    HasDerivAt f v t ↔ HasDerivAt (fun s => (f s).val) v.val t := by
  constructor
  · intro h
    exact S.subtypeL.hasFDerivAt.comp_hasDerivAt t h
  · intro h
    obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    have inv (w : S) : p w.val = w := DFunLike.congr_fun hp w
    have he := (LinearMap.toContinuousLinearMap p).hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun s => p (f s).val) (p v.val) t at he
    simpa only [inv] using he

/-- Pochodna przez rzeczywistą inkluzję podprzestrzeni. -/
theorem color_deriv_iff {f : ℝ → Color} {v : Color} {t : ℝ} :
    HasDerivAt f v t ↔ HasDerivAt (fun s => (f s).val) v.val t :=
  subspace_deriv_iff colorSpace

/-- Lewa akcja generatora elektrycznego. Znak minus odpowiada A' = −E. -/
def linkSpeed (U : Mat2) (E : Color) : Mat2 := (-Complex.I) • (E.val * U)

theorem linkSpeed_smul (U : Mat2) (E : Color) (c : ℝ) :
    linkSpeed U (c • E) = c • linkSpeed U E := by
  simp only [linkSpeed, Submodule.coe_smul, Matrix.smul_mul, smul_comm c]

theorem gram_rate {U : ℝ → Mat2} {t : ℝ} {E : Color}
    (h : HasDerivAt U (linkSpeed (U t) E) t) :
    HasDerivAt (fun s => (U s)ᴴ * U s) 0 t := by
  have ha : HasDerivAt (fun s => (U s)ᴴ) (linkSpeed (U t) E)ᴴ t := h.star
  refine (ha.mul h).congr_deriv ?_
  rw [linkSpeed, conjTranspose_smul, conjTranspose_mul, herm, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, neg_smul,
    add_neg_cancel]

theorem entry_rate {M : ℝ → Mat2} {V : Mat2} {t : ℝ} (hd : HasDerivAt M V t)
    (i j : Fin 2) : HasDerivAt (fun s => M s i j) (V i j) t :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt t hd

theorem det_rate {U : ℝ → Mat2} {t : ℝ} {E : Color}
    (h : HasDerivAt U (linkSpeed (U t) E) t) :
    HasDerivAt (fun s => (U s).det) 0 t := by
  simp only [Matrix.det_fin_two]
  refine (((entry_rate h 0 0).mul (entry_rate h 1 1)).sub
    ((entry_rate h 0 1).mul (entry_rate h 1 0))).congr_deriv ?_
  have ht := traceless E
  rw [Matrix.trace_fin_two] at ht
  simp only [linkSpeed, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [eq_neg_of_add_eq_zero_right ht]
  ring

/-- Krzywa w grupie dla dowolnego generatora, również zerowego. -/
theorem generator_curve (K : Color) :
    ∃ γ : ℝ → Mat2, γ 0 = 1 ∧ (∀ t, IsSU2Mat (γ t)) ∧
      HasDerivAt γ (Complex.I • K.val) 0 := by
  obtain ⟨c,L,hL,hs,he⟩ := generator_unit_axis (K := K.val) K.property
  refine ⟨fun t => turn L (c * t), by simp [turn_zero], fun t => turn_su2 hL hs _, ?_⟩
  have hc : HasDerivAt (fun t => (Real.cos t : ℂ)) ((-Real.sin (0 : ℝ) : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_cos 0)
  have hd : HasDerivAt (fun t => (Real.sin t : ℂ)) ((Real.cos 0 : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_sin 0)
  have ht : HasDerivAt (turn L) (Complex.I • L) (c * 0) := by
    rw [mul_zero]
    refine ((hc.smul_const (1 : Mat2)).add
      ((hd.mul_const Complex.I).smul_const L)).congr_deriv ?_
    simp
  refine (ht.scomp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul c)).congr_deriv ?_
  rw [mul_one, he, Complex.coe_smul, smul_comm c]

theorem adj_rate {G : ℝ → Mat2} (hG : ∀ t, IsUnitaryMat (G t))
    (h0 : G 0 = 1) {K : Color} (hd : HasDerivAt G (Complex.I • K.val) 0) (A : Color) :
    HasDerivAt (fun t => adj (hG t) A) (bracket K A) 0 := by
  apply color_deriv_iff.mpr
  have ha : HasDerivAt (fun s => (G s)ᴴ) (Complex.I • K.val)ᴴ 0 := hd.star
  refine ((hd.mul_const A.val).mul ha).congr_deriv ?_
  simp only [h0, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, herm, Complex.star_def, Complex.conj_I,
    Matrix.smul_mul, Matrix.mul_smul, bracket, smul_sub]
  rw [neg_smul, sub_eq_add_neg]

/-- W pochodnej przychodzącego strumienia elektrycznego wkłady od
ruchu łącza się znoszą, bo E komutuje z generatorem tego ruchu. -/
theorem incoming_rate {U : ℝ → Mat2} {E : ℝ → Color} {V : Color} {t : ℝ}
    (hU : HasDerivAt U (linkSpeed (U t) (E t)) t) (hE : HasDerivAt E V t) :
    HasDerivAt (fun s => (U s)ᴴ * (E s).val * U s) ((U t)ᴴ * V.val * U t) t := by
  have ha : HasDerivAt (fun s => (U s)ᴴ) (linkSpeed (U t) (E t))ᴴ t := hU.star
  refine ((ha.mul (color_deriv_iff.mp hE)).mul hU).congr_deriv ?_
  rw [linkSpeed, conjTranspose_smul, conjTranspose_mul, herm, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg]
  simp only [Pi.mul_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [neg_smul]
  abel

end SeedCore.V5.B1YM
