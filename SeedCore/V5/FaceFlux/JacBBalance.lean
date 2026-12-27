import SeedCore.V5.FaceFlux.JacBLink
import SeedCore.V5.YangMills.B1YMHomogeneous

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.V5.B1YM.Tilt
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.L5_JRCurrent (generator_unit_axis)

/-! Weryfikacja niepustości przesuniętego więzu. Dowolny jego człon
kolorowy równoważymy pędem i położeniem Higgsa, nadal przy E = 0.
Nie postulujemy, że poprawka znika w specjalnie dobranym punkcie. -/

private def offAxis (z : ℂ) : Color :=
  ⟨!![0, Complex.I * z; star (Complex.I * z), 0],
    by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
    by simp [Matrix.trace_fin_two]⟩

private theorem anti_axis_raw (K : Color) :
    ∃ M : Color, M.val ≠ 0 ∧ M.val * K.val = -(K.val * M.val) := by
  have he : K.val 1 1 = -K.val 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa only [Matrix.trace_fin_two] using traceless K)
  have hc : K.val 1 0 = star (K.val 0 1) := (congrFun (congrFun (herm K) 1) 0).symm
  by_cases h : K.val 0 1 = 0
  · refine ⟨axisX, ?_, ?_⟩
    · intro hz
      have hh := axisX_sq
      rw [hz, Matrix.zero_mul] at hh
      exact zero_ne_one hh
    · ext i j : 2
      fin_cases i <;> fin_cases j <;>
        simp [axisX, Matrix.mul_apply, Fin.sum_univ_two, he, hc, h]
  · refine ⟨offAxis (K.val 0 1), ?_, ?_⟩
    · intro hz
      exact (mul_ne_zero Complex.I_ne_zero h) (congrFun (congrFun hz 0) 1)
    · ext i j : 2
      fin_cases i <;> fin_cases j <;>
        simp [offAxis, Matrix.mul_apply, Fin.sum_univ_two, he, hc] <;> ring

private theorem anti_axis (K : Color) :
    ∃ A : Color, A.val * A.val = 1 ∧ A.val * K.val = -(K.val * A.val) := by
  obtain ⟨M, hm, ha⟩ := anti_axis_raw K
  obtain ⟨c, L, hL, hs, he⟩ := generator_unit_axis M.property
  have hc : (c : ℂ) ≠ 0 := by
    intro hz
    rw [he, hz, zero_smul] at hm
    exact hm rfl
  refine ⟨⟨L, hL⟩, hs, ?_⟩
  rw [he, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg] at ha
  exact smul_right_injective Mat2 hc ha

private theorem bracket_scale (A D : Color) (c : ℝ) :
    bracket A (c • D) = c • bracket A D := by
  apply Subtype.ext
  simp only [bracket, Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, smul_comm c]

/-- Każdy kolor jest pojedynczym momentem Higgsa. Wybieramy A o A² = 1
antykomutujące z K. Wtedy [A,[K,A]] = 4K w konwencji 36A. -/
theorem higgs_pair (K : Color) : ∃ A D : Color, bracket A D = K := by
  obtain ⟨A, hs, ha⟩ := anti_axis K
  have h₁ : A.val * (K.val * A.val) = -K.val := by
    rw [← Matrix.mul_assoc, ha, neg_mul, Matrix.mul_assoc, hs, Matrix.mul_one]
  have h₂ : A.val * (A.val * K.val) = K.val := by
    rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
  have h₃ : K.val * A.val * A.val = K.val := by
    rw [Matrix.mul_assoc, hs, Matrix.mul_one]
  have h₄ : A.val * K.val * A.val = -K.val := by rw [Matrix.mul_assoc, h₁]
  have h : bracket A (bracket K A) = (4 : ℝ) • K := by
    apply Subtype.ext
    simp only [bracket, Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
      smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.mul_sub, Matrix.sub_mul, h₁, h₂, h₃, h₄]
    module
  refine ⟨A, (1/4 : ℝ) • bracket K A, ?_⟩
  rw [bracket_scale, h, smul_smul]
  norm_num

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Zerowy poziom G + R istnieje dla dowolnych łączy i zadanego R.
Wystarczy jedno dynamiczne pole Higgsa, bez fermionów i bez tła. -/
theorem balanced_state (U : Links n) (hu : ∀ a x, IsSU2Mat (U a x)) (R : Scalar n) :
    ∃ s : Phase n, Physical s ∧ s.1.1 = U ∧ s.2.1 = 0 ∧ s.1.2.2 = 0 ∧
      ∀ x, gauss s x + (R x).val = 0 := by
  choose A D h using fun x => higgs_pair (R x)
  refine ⟨((U, A, 0), 0, D), hu, rfl, rfl, rfl, ?_⟩
  intro x
  simp [gauss, covDivE, h, vacuum_charge]

end SeedCore.V5.JacB
