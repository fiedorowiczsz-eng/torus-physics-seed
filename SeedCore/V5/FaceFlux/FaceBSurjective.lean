import SeedCore.V5.YangMills.B1YMTilt

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Surjektywność momentu pary (Φ,Π) w każdym węźle. Potrzebna do
testowania poziomu zerowego poprawionego więzu przy E = 0, Ψ = 0.
Nie postulujemy, że niezerowy kolor można zrealizować jako moment.
Konstruujemy obie macierze w algebrze hermitowskiej.
-/

open SeedCore.V5.B1YM.Tilt

theorem square_central (K : Color) (M : Mat2) :
    M * (K.val * K.val) = (K.val * K.val) * M := by
  obtain ⟨c,L,_,hs,he⟩ := generator_unit_axis K.property
  have hk : K.val * K.val = (c : ℂ) • ((c : ℂ) • (1 : Mat2)) := by
    rw [he,Matrix.smul_mul,Matrix.mul_smul,hs]
  rw [hk,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul]

theorem bracket_anticommutes (A K : Color) :
    (bracket A K).val * K.val + K.val * (bracket A K).val = 0 := by
  simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc,smul_sub]
  rw [square_central,Matrix.mul_assoc]
  abel

theorem diagonal_anticommutes {K : Color} (h : bracket axisZ K = 0) :
    axisX.val * K.val + K.val * axisX.val = 0 := by
  have he : Complex.I • (axisZ.val * K.val - K.val * axisZ.val) = (0 : Mat2) :=
    congrArg Subtype.val h
  have hc := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left Complex.I_ne_zero)
  have he₁ : K.val 0 1 = -K.val 0 1 := by
    simpa [axisZ,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat2 => M 0 1) hc
  have he₂ : -K.val 1 0 = K.val 1 0 := by
    simpa [axisZ,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat2 => M 1 0) hc
  have hz : K.val 0 1 = 0 := by linear_combination he₁ / 2
  have hw : K.val 1 0 = 0 := by linear_combination -he₂ / 2
  have ht := traceless K
  rw [Matrix.trace_fin_two] at ht
  ext i j : 2
  simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [axisX,hz,hw,ht,add_comm (K.val 1 1) (K.val 0 0)]

theorem anticommuting_axis (K : Color) :
    ∃ A : Color, A.val * A.val = 1 ∧ A.val * K.val + K.val * A.val = 0 := by
  by_cases h : bracket axisZ K = 0
  · exact ⟨axisX,axisX_sq,diagonal_anticommutes h⟩
  obtain ⟨c,L,hL,hs,he⟩ := generator_unit_axis (bracket axisZ K).property
  have hc : (c : ℂ) ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at he
    exact h (Subtype.ext he)
  have ha := bracket_anticommutes axisZ K
  rw [he,Matrix.smul_mul,Matrix.mul_smul,← smul_add] at ha
  exact ⟨⟨L,hL⟩,hs,(smul_eq_zero.mp ha).resolve_left hc⟩

theorem realize_moment (K : Color) : ∃ A D : Color, bracket A D = K := by
  obtain ⟨A,hA,hK⟩ := anticommuting_axis K
  have ha : A.val * (K.val * A.val) = -K.val := by
    rw [eq_neg_of_add_eq_zero_right hK,Matrix.mul_neg,← Matrix.mul_assoc,hA,Matrix.one_mul]
  have hb : (bracket A (bracket A K)).val = -((4 : ℝ) • K.val) := by
    simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_assoc]
    rw [ha,hA,Matrix.mul_one,← Matrix.mul_assoc,hA,Matrix.one_mul,← smul_sub,smul_smul,
      Complex.I_mul_I,neg_one_smul]
    rw [show (4 : ℝ) = 2+2 by norm_num,add_smul,two_smul]
    abel
  refine ⟨A,(-1/4 : ℝ) • bracket A K,?_⟩
  apply Subtype.ext
  have hc (r : ℝ) (V : Color) : (bracket A (r • V)).val = r • (bracket A V).val := by
    simp only [bracket,Submodule.coe_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_comm r]
  rw [hc,hb,smul_neg,smul_smul]
  norm_num

end SeedCore.V5.FaceB
