import SeedCore.L5_SU3YangMillsDynamics

/-!
# SeedCore.L5_SpinMagneticAndNoether — Podwójne nakrycie `SU(2) → SO(3)`, algebra Clifforda `Cl(1,3)`, czynnik `g = 2` i wektor Poyntinga

Wersja 10 (zawiera poprawki z `28_POPRAWKI_FALE_7_8_9.diff` oraz odcięcie zależności od
`L5_ElectroweakChiral`, aby główny pakiet `SeedCoreV2` był całkowicie niezależny od `SeedExtensions`):
1. **Podwójne nakrycie `SU(2) → SO(3)` (`su2ToSO3`, jądro `{1, -1}` — formalne `720°`):**
   - `su2ToSO3 U a b = (1/2) Re Tr(σ_a U σ_b Uᴴ)`.
   - `su2ToSO3_one`, `su2ToSO3_neg_one`, `su2ToSO3_mul`, `su2ToSO3_orthogonal`,
     `su2ToSO3_ker_eq_pm_one` (`su2ToSO3 U = 1 ↔ U = 1 ∨ U = -1`).
2. **Algebra Clifforda `Cl(1,3)` w bazie Weyla (`gammaWeyl`, `clifford_anticomm`):**
   - `{γ^μ, γ^ν} = 2 η^{μν} I₄`, `(γ⁰)ᴴ = γ⁰`, `(γⁱ)ᴴ = -γⁱ`.
3. **Tożsamość operatorowa Pauliego (`g = 2`, `pauli_square_g2_identity`, `pauli_g2_magnetic_coupling`):**
   - `(σ · π)² = π² I₂ - q (σ · B)` przy `[π_a, π_b] = i q ε_{abc} B_c`.
4. **Dyskretny wektor Poyntinga `E × B` i moment magnetyczny z prądu.**
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L5_SpinMagneticAndNoether

open SeedCore L0_Seed
open Matrix
open scoped BigOperators

/-- Warunek przynależności do `SU(2)` (lokalna definicja bez importu `L5_ElectroweakChiral`). -/
def IsSU2Mat (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Matrix.det U = 1

/-! ### 1. Macierze Pauliego i podwójne nakrycie `SU(2) → SO(3)` (jądro `{I, -I}` = formalne `720°`) -/

def sigmaMat (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match a.val, i.val, j.val with
    | 0, 0, 1 => 1 | 0, 1, 0 => 1
    | 1, 0, 1 => -Complex.I | 1, 1, 0 => Complex.I
    | 2, 0, 0 => 1 | 2, 1, 1 => -1
    | _, _, _ => 0

private theorem sigmaMat_zero : sigmaMat 0 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem sigmaMat_one : sigmaMat 1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem sigmaMat_two : sigmaMat 2 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem sigmaMat_hermitian (a : Fin 3) : (sigmaMat a)ᴴ = sigmaMat a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [sigmaMat, Matrix.conjTranspose_apply, Complex.conj_I]

def su2ToSO3 (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b =>
    (1 / 2 : ℝ) * (Matrix.trace (sigmaMat a * U * sigmaMat b * Uᴴ)).re

theorem su2ToSO3_one : su2ToSO3 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [su2ToSO3, sigmaMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem su2ToSO3_neg_one : su2ToSO3 (-1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [su2ToSO3, sigmaMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private theorem sigmaMat_completeness_traceless {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hTr : Matrix.trace M = 0) :
    M = ∑ c : Fin 3, ((1 / 2 : ℂ) * Matrix.trace (sigmaMat c * M)) • sigmaMat c := by
  have htr : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTr
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Fin.sum_univ_three, sigmaMat_zero, sigmaMat_one, sigmaMat_two, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (1 / 2 : ℂ) * htr
  · simp [Fin.sum_univ_three, sigmaMat_zero, sigmaMat_one, sigmaMat_two, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (1 / 2 : ℂ) * (M 0 1 - M 1 0) * Complex.I_sq
  · simp [Fin.sum_univ_three, sigmaMat_zero, sigmaMat_one, sigmaMat_two, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (1 / 2 : ℂ) * (M 1 0 - M 0 1) * Complex.I_sq
  · simp [Fin.sum_univ_three, sigmaMat_zero, sigmaMat_one, sigmaMat_two, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (1 / 2 : ℂ) * htr

private theorem trace_sigma_conj_im_zero (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 3) :
    (Matrix.trace (sigmaMat a * U * sigmaMat b * Uᴴ)).im = 0 := by
  have hstar : star (Matrix.trace (sigmaMat a * U * sigmaMat b * Uᴴ)) =
      Matrix.trace (sigmaMat a * U * sigmaMat b * Uᴴ) := by
    have hst (M : Matrix (Fin 2) (Fin 2) ℂ) : star (Matrix.trace M) = Matrix.trace Mᴴ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, star_sum]
    rw [hst, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, sigmaMat_hermitian, sigmaMat_hermitian,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (sigmaMat a)]
    simp only [Matrix.mul_assoc]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem su2ToSO3_mul {U V : Matrix (Fin 2) (Fin 2) ℂ} (hV : IsSU2Mat V) :
    su2ToSO3 (U * V) = su2ToSO3 U * su2ToSO3 V := by
  have htrV (b : Fin 3) : Matrix.trace (V * sigmaMat b * Vᴴ) = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV.1, Matrix.one_mul]
    fin_cases b <;> simp [sigmaMat, Matrix.trace, Fin.sum_univ_two]
  ext a b
  have hdecomp := sigmaMat_completeness_traceless (htrV b)
  have hUV : sigmaMat a * (U * V) * sigmaMat b * (U * V)ᴴ =
      ∑ c : Fin 3, ((1 / 2 : ℂ) * Matrix.trace (sigmaMat c * (V * sigmaMat b * Vᴴ))) •
        (sigmaMat a * U * sigmaMat c * Uᴴ) := by
    have h1 : sigmaMat a * (U * V) * sigmaMat b * (U * V)ᴴ =
        sigmaMat a * U * (V * sigmaMat b * Vᴴ) * Uᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h1]
    conv_lhs => rw [hdecomp]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have htr : Matrix.trace (sigmaMat a * (U * V) * sigmaMat b * (U * V)ᴴ) =
      ∑ c : Fin 3, ((1 / 2 : ℂ) * Matrix.trace (sigmaMat c * V * sigmaMat b * Vᴴ)) *
        Matrix.trace (sigmaMat a * U * sigmaMat c * Uᴴ) := by
    rw [hUV, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  simp only [su2ToSO3, Matrix.of_apply, Matrix.mul_apply, htr, Complex.re_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have him1 := trace_sigma_conj_im_zero V c b
  have him2 := trace_sigma_conj_im_zero U a c
  simp only [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, him1, him2]
  ring

theorem su2ToSO3_orthogonal {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsSU2Mat U) :
    (su2ToSO3 U)ᵀ * su2ToSO3 U = 1 := by
  have hT : (su2ToSO3 U)ᵀ = su2ToSO3 Uᴴ := by
    ext a b
    have hcyc :
        Matrix.trace (sigmaMat b * U * sigmaMat a * Uᴴ) =
        Matrix.trace (sigmaMat a * Uᴴ * sigmaMat b * U) := by
      have h1 : sigmaMat b * U * sigmaMat a * Uᴴ = (sigmaMat b * U) * (sigmaMat a * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      have h2 : sigmaMat a * Uᴴ * sigmaMat b * U = (sigmaMat a * Uᴴ) * (sigmaMat b * U) := by
        simp only [Matrix.mul_assoc]
      rw [h1, h2, Matrix.trace_mul_comm]
    simp only [Matrix.transpose_apply, su2ToSO3, Matrix.of_apply, Matrix.conjTranspose_conjTranspose]
    rw [hcyc]
  rw [hT, ← su2ToSO3_mul hU, hU.1, su2ToSO3_one]

theorem su2ToSO3_ker_eq_pm_one {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsSU2Mat U) :
    su2ToSO3 U = 1 ↔ U = 1 ∨ U = -1 := by
  constructor
  · intro h1
    have hcomm (b : Fin 3) : U * sigmaMat b * Uᴴ = sigmaMat b := by
      have htr : Matrix.trace (U * sigmaMat b * Uᴴ) = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU.1, Matrix.one_mul]
        fin_cases b <;> simp [sigmaMat, Matrix.trace, Fin.sum_univ_two]
      rw [sigmaMat_completeness_traceless htr]
      have hcoef (c : Fin 3) : (1 / 2 : ℂ) * Matrix.trace (sigmaMat c * (U * sigmaMat b * Uᴴ)) =
          if c = b then 1 else 0 := by
        have hre := congrFun (congrFun h1 c) b
        have him := trace_sigma_conj_im_zero U c b
        simp only [su2ToSO3, Matrix.of_apply, Matrix.one_apply] at hre
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
            Complex.one_re, Complex.one_im, Matrix.mul_assoc] at hre ⊢
          split_ifs with hcb <;> simp [hcb] at hre ⊢ <;> linarith
        · simp only [Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
            Complex.one_re, Complex.one_im, Matrix.mul_assoc] at him ⊢
          split_ifs with hcb <;> simp [him]
      simp_rw [hcoef]
      simp
    have h0 : U * sigmaMat 0 = sigmaMat 0 * U := by
      calc U * sigmaMat 0 = (U * sigmaMat 0 * Uᴴ) * U := by rw [Matrix.mul_assoc, hU.1, Matrix.mul_one]
        _ = sigmaMat 0 * U := by rw [hcomm 0]
    have h2 : U * sigmaMat 2 = sigmaMat 2 * U := by
      calc U * sigmaMat 2 = (U * sigmaMat 2 * Uᴴ) * U := by rw [Matrix.mul_assoc, hU.1, Matrix.mul_one]
        _ = sigmaMat 2 * U := by rw [hcomm 2]
    have h01 : U 0 1 = 0 := by
      have := congrFun (congrFun h2 0) 1
      simp [sigmaMat, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination -(1 / 2 : ℂ) * this
    have h10 : U 1 0 = 0 := by
      have := congrFun (congrFun h2 1) 0
      simp [sigmaMat, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination (1 / 2 : ℂ) * this
    have hdiag : U 0 0 = U 1 1 := by
      have := congrFun (congrFun h0 0) 1
      simp [sigmaMat, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have hdet : U 0 0 * U 0 0 = 1 := by
      have hd := hU.2.2
      rw [Matrix.det_fin_two, h01, h10, ← hdiag] at hd
      linear_combination hd
    have hsq : (U 0 0 - 1) * (U 0 0 + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hsq with hp | hm
    · left
      have h00 : U 0 0 = 1 := sub_eq_zero.mp hp
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, ← hdiag]
    · right
      have h00 : U 0 0 = -1 := eq_neg_of_add_eq_zero_left hm
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, ← hdiag]
  · rintro (rfl | rfl)
    · exact su2ToSO3_one
    · exact su2ToSO3_neg_one

/-! ### 2. Algebra Clifforda `Cl(1,3)` (macierze Diraca `γ⁰, γ¹, γ², γ³` w bazie Weyla) -/

def minkowskiEta (μ ν : Fin 4) : ℂ :=
  if μ = ν then (if μ = 0 then 1 else -1) else 0

def gammaWeyl (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  match μ.val with
  | 0 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  | 1 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
  | _ => !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

theorem clifford_anticomm (μ ν : Fin 4) :
    gammaWeyl μ * gammaWeyl ν + gammaWeyl ν * gammaWeyl μ =
      (2 * minkowskiEta μ ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;> fin_cases j <;>
    simp [gammaWeyl, minkowskiEta] <;> norm_num

theorem gammaWeyl_hermitian_zero : (gammaWeyl 0)ᴴ = gammaWeyl 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gammaWeyl, Matrix.conjTranspose_apply]

theorem gammaWeyl_antihermitian_spatial (k : Fin 3) :
    (gammaWeyl k.succ)ᴴ = -gammaWeyl k.succ := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [gammaWeyl, Matrix.conjTranspose_apply, Complex.conj_I]

/-! ### 3. Tożsamość Pauliego i czynnik giromagnetyczny `g = 2` -/

def pauliDotOp {R : Type*} [Ring R] [Algebra ℂ R] (π : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![π 2, π 0 - Complex.I • π 1; π 0 + Complex.I • π 1, -π 2]

theorem pauli_square_g2_identity {R : Type*} [Ring R] [Algebra ℂ R] (π : Fin 3 → R) :
    let c0 := π 1 * π 2 - π 2 * π 1
    let c1 := π 2 * π 0 - π 0 * π 2
    let c2 := π 0 * π 1 - π 1 * π 0
    pauliDotOp π * pauliDotOp π =
      !![π 0 * π 0 + π 1 * π 1 + π 2 * π 2 + Complex.I • c2,
         Complex.I • c0 + c1;
         Complex.I • c0 - c1,
         π 0 * π 0 + π 1 * π 1 + π 2 * π 2 - Complex.I • c2] := by
  intro c0 c1 c2
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [pauliDotOp, c0, c1, c2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, neg_neg,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_sub, smul_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    abel

theorem pauli_g2_magnetic_coupling {R : Type*} [Ring R] [Algebra ℂ R]
    (π B : Fin 3 → R) (q : ℂ)
    (h0 : π 1 * π 2 - π 2 * π 1 = (Complex.I * q) • B 0)
    (h1 : π 2 * π 0 - π 0 * π 2 = (Complex.I * q) • B 1)
    (h2 : π 0 * π 1 - π 1 * π 0 = (Complex.I * q) • B 2) :
    pauliDotOp π * pauliDotOp π =
      (π 0 * π 0 + π 1 * π 1 + π 2 * π 2) • (1 : Matrix (Fin 2) (Fin 2) R) -
      q • pauliDotOp B := by
  rw [pauli_square_g2_identity π, h0, h1, h2]
  have hI2 : Complex.I * (Complex.I * q) = -q := by
    calc Complex.I * (Complex.I * q) = (Complex.I * Complex.I) * q := (mul_assoc _ _ _).symm
      _ = -q := by rw [Complex.I_mul_I, neg_one_mul]
  have hI3 : q * Complex.I = Complex.I * q := mul_comm q Complex.I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [pauliDotOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      smul_eq_mul, smul_smul, smul_sub, smul_add, smul_neg, mul_one, mul_zero,
      zero_sub, hI2, hI3, neg_smul] <;>
    abel

/-! ### 4. Iloczyn wektorowy 3D, wektor Poyntinga `E × B` i moment magnetyczny -/

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, u a * v a

theorem dot3_cross3_left (u v : Fin 3 → ℝ) : dot3 u (cross3 u v) = 0 := by
  unfold dot3 cross3
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem dot3_cross3_right (u v : Fin 3 → ℝ) : dot3 v (cross3 u v) = 0 := by
  unfold dot3 cross3
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

def poyntingVec (E B : Fin 3 → ℝ) : Fin 3 → ℝ := cross3 E B

theorem poynting_perp_E_and_B (E B : Fin 3 → ℝ) :
    dot3 E (poyntingVec E B) = 0 ∧ dot3 B (poyntingVec E B) = 0 :=
  ⟨dot3_cross3_left E B, dot3_cross3_right E B⟩

def latticeMagMoment {ι : Type*} (s : Finset ι) (pos cur : ι → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => (1 / 2 : ℝ) * ∑ x ∈ s, cross3 (pos x) (cur x) a

#print axioms su2ToSO3_one
#print axioms su2ToSO3_neg_one
#print axioms su2ToSO3_mul
#print axioms su2ToSO3_orthogonal
#print axioms su2ToSO3_ker_eq_pm_one
#print axioms clifford_anticomm
#print axioms gammaWeyl_hermitian_zero
#print axioms gammaWeyl_antihermitian_spatial
#print axioms pauli_square_g2_identity
#print axioms pauli_g2_magnetic_coupling
#print axioms poynting_perp_E_and_B

end SeedCore.L5_SpinMagneticAndNoether
