import SeedCore.L3_LatticeHodge
import SeedAlternatives
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# SeedCore.L3_LatticeNonAbelian — Jednolita krata nieabelowa `U(N)/SU(N)` i algebra `SU(3)` na `Sites n`

Zastępuje trzy niekompatybilne ręczne reprezentacje macierzy (`Mat4C`, `OpC n`, `MacierzC n`)
oraz zdublowane definicje `gellMann` (`SID.Act15` vs `HurwitzSU3GWAndDerrickSkyrme`)
jednym kanonicznym modułem na standardowym `Matrix (Fin N) (Fin N) ℂ` i tej samej kracie `Sites n`:
1. `NonAbelianLinks n N` i unitarność łączy `IsUnitaryMat`.
2. `nonAbelianGaugeTransform` i `plaquette`:
   - `plaquette_unitary`: iloczyn unitarnych łączy w plakietce jest unitarny,
   - `plaquette_gauge_covariant`: dokładna kowariancja cechowania `P' = G x * P * (G x)ᴴ`.
3. Działanie plakietkowe Wilsona `wilsonPlaquetteAction`:
   - `wilsonPlaquetteAction_gauge_invariant`: ścisła niezmienniczość pod lokalnym `U(N)/SU(N)`,
   - `wilsonPlaquetteAction_nonneg` i `wilsonPlaquetteAction_eq_zero_iff`:
     `0 ≤ N - Re(Tr P)` oraz `N - Re(Tr P) = 0 ↔ P = 1` dla dowolnego wymiaru `N`.
4. **Bezpośrednie zanurzenie sektora abelowego `U(1)` (`N = 1`):**
   `abelianToMatrix q A` odwzorowuje pole łączy `LinkArray n` w `NonAbelianLinks n 1`,
   a `abelian_plaquette_eq_flux` i `abelian_wilsonAction_eq_one_sub_cos` dowodzą, że
   plakietka nieabelowa dla `N = 1` odtwarza dokładnie `fourierPhase (q * flux A a b x)`
   oraz działanie `1 - cos(q * flux A a b x)`.
5. **Kanoniczna algebra `SU(3)` Gell-Manna na `Matrix (Fin 3) (Fin 3) ℂ`:**
   hermitowskość, bezśladowość, ortogonalność `Tr(λ_a λ_b) = 2 δ_{ab}` i Casimir `C_F = 4/3`.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace SeedCore.L3_LatticeNonAbelian

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open Matrix
open scoped BigOperators

/-! ### 1. Macierze unitarne i nieujemność działania Wilsona dla dowolnego `N` -/

def IsUnitaryMat {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

theorem isUnitaryMat_one (N : ℕ) : IsUnitaryMat (1 : Matrix (Fin N) (Fin N) ℂ) := by
  exact ⟨by simp, by simp⟩

theorem isUnitaryMat_conjTranspose {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : IsUnitaryMat U) : IsUnitaryMat Uᴴ :=
  ⟨by simpa using hU.2, by simpa using hU.1⟩

theorem isUnitaryMat_mul {N : ℕ} {U V : Matrix (Fin N) (Fin N) ℂ}
    (hU : IsUnitaryMat U) (hV : IsUnitaryMat V) : IsUnitaryMat (U * V) := by
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V, hU.1, Matrix.one_mul, hV.1]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ Uᴴ, hV.2, Matrix.one_mul, hU.2]

def wilsonActionMat {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (N : ℝ) - (Matrix.trace P).re

private theorem unitary_col_norm_sq_sum {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnitaryMat P) (i : Fin N) :
    (∑ j : Fin N, ‖P j i‖ ^ 2) = 1 := by
  have h1 := congrFun (congrFun hP.1 i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem wilsonActionMat_nonneg {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnitaryMat P) : 0 ≤ wilsonActionMat P := by
  unfold wilsonActionMat Matrix.trace Matrix.diag
  rw [Complex.re_sum]
  have hle (i : Fin N) : (P i i).re ≤ 1 := by
    have hsum := unitary_col_norm_sq_sum hP i
    have hdiag : ‖P i i‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖P j i‖) (Finset.mem_univ i)
    have hre_sq : (P i i).re ^ 2 ≤ 1 := by
      have : (P i i).re ^ 2 + (P i i).im ^ 2 = ‖P i i‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [sq_nonneg (P i i).im]
    nlinarith [sq_nonneg ((P i i).re - 1)]
  have hsum : (∑ i : Fin N, (P i i).re) ≤ (N : ℝ) := by
    calc (∑ i : Fin N, (P i i).re) ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hle i
      _ = (N : ℝ) := by simp
  linarith

theorem wilsonActionMat_eq_zero_iff {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnitaryMat P) : wilsonActionMat P = 0 ↔ P = 1 := by
  constructor
  · intro h0
    unfold wilsonActionMat Matrix.trace Matrix.diag at h0
    rw [Complex.re_sum] at h0
    have hterm_nn (i : Fin N) : 0 ≤ 1 - (P i i).re := by
      have hsum := unitary_col_norm_sq_sum hP i
      have hdiag : ‖P i i‖ ^ 2 ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖P j i‖) (Finset.mem_univ i)
      have hre_sq : (P i i).re ^ 2 ≤ 1 := by
        have : (P i i).re ^ 2 + (P i i).im ^ 2 = ‖P i i‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith [sq_nonneg (P i i).im]
      nlinarith [sq_nonneg ((P i i).re - 1)]
    have hsum0 : (∑ i : Fin N, (1 - (P i i).re)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      linarith
    have hre1 (i : Fin N) : (P i i).re = 1 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp hsum0 i (Finset.mem_univ i)
      linarith
    have hdiag1 (i : Fin N) : P i i = 1 := by
      have hsum := unitary_col_norm_sq_sum hP i
      have hle : ‖P i i‖ ^ 2 ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖P j i‖) (Finset.mem_univ i)
      have hns : (P i i).re ^ 2 + (P i i).im ^ 2 = ‖P i i‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have him0 : (P i i).im = 0 := by
        rw [hre1 i] at hns
        nlinarith [sq_nonneg (P i i).im]
      exact Complex.ext (hre1 i) him0
    ext j i
    by_cases hji : j = i
    · subst hji
      simp [hdiag1 j]
    · have hsum := unitary_col_norm_sq_sum hP i
      have hrest : (∑ k ∈ Finset.univ.erase i, ‖P k i‖ ^ 2) = 0 := by
        have hsp := Finset.add_sum_erase Finset.univ (fun k => ‖P k i‖ ^ 2) (Finset.mem_univ i)
        rw [hdiag1 i, norm_one, one_pow] at hsp
        linarith
      have hkj : ‖P j i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖P k i‖)).mp hrest j
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have hp0 : P j i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hkj)
      simp [hji, hp0]
  · rintro rfl
    unfold wilsonActionMat
    simp

/-! ### 2. Pola łączy nieabelowych na kanonicznej kracie `Sites n` -/

section LatticeGauge
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

abbrev NonAbelianLinks (n : Fin 3 → ℕ) (N : ℕ) : Type :=
  Fin 3 → Sites n → Matrix (Fin N) (Fin N) ℂ

abbrev GaugeField (n : Fin 3 → ℕ) (N : ℕ) : Type :=
  Sites n → Matrix (Fin N) (Fin N) ℂ

def nonAbelianGaugeTransform {N : ℕ} (G : GaugeField n N) (U : NonAbelianLinks n N) :
    NonAbelianLinks n N :=
  fun a x => G x * U a x * (G (after a x))ᴴ

def plaquette {N : ℕ} (U : NonAbelianLinks n N) (a b : Fin 3) (x : Sites n) :
    Matrix (Fin N) (Fin N) ℂ :=
  U a x * U b (after a x) * (U a (after b x))ᴴ * (U b x)ᴴ

def wilsonPlaquetteAction {N : ℕ} (U : NonAbelianLinks n N) (a b : Fin 3) (x : Sites n) : ℝ :=
  wilsonActionMat (plaquette U a b x)

theorem plaquette_unitary {N : ℕ} {U : NonAbelianLinks n N}
    (hU : ∀ a x, IsUnitaryMat (U a x)) (a b : Fin 3) (x : Sites n) :
    IsUnitaryMat (plaquette U a b x) :=
  isUnitaryMat_mul
    (isUnitaryMat_mul
      (isUnitaryMat_mul (hU a x) (hU b (after a x)))
      (isUnitaryMat_conjTranspose (hU a (after b x))))
    (isUnitaryMat_conjTranspose (hU b x))

/-- **Kowariancja cechowania plakietki `U(N)/SU(N)` na `Sites n`:**
`P_{ab}(G · U)(x) = G(x) · P_{ab}(U)(x) · G(x)ᴴ`. -/
theorem plaquette_gauge_covariant {N : ℕ} (G : GaugeField n N)
    (hG : ∀ x, IsUnitaryMat (G x)) (U : NonAbelianLinks n N) (a b : Fin 3) (x : Sites n) :
    plaquette (nonAbelianGaugeTransform G U) a b x =
      G x * plaquette U a b x * (G x)ᴴ := by
  unfold plaquette nonAbelianGaugeTransform
  simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [after_comm a b]
  have hc (y : Sites n) (R : Matrix (Fin N) (Fin N) ℂ) : (G y)ᴴ * (G y * R) = R := by
    rw [← Matrix.mul_assoc, (hG y).1, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hc]

/-- **Ścisła lokalna niezmienniczość cechowania `U(N)/SU(N)` działania Wilsona na `Sites n`.** -/
theorem wilsonPlaquetteAction_gauge_invariant {N : ℕ} (G : GaugeField n N)
    (hG : ∀ x, IsUnitaryMat (G x)) (U : NonAbelianLinks n N) (a b : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction (nonAbelianGaugeTransform G U) a b x =
      wilsonPlaquetteAction U a b x := by
  unfold wilsonPlaquetteAction wilsonActionMat
  rw [plaquette_gauge_covariant G hG U a b x, Matrix.trace_mul_comm (G x * plaquette U a b x),
      ← Matrix.mul_assoc, (hG x).1, Matrix.one_mul]

/-! ### 3. Zanurzenie sektora abelowego `U(1)` na polu `LinkArray n` jako `N = 1` -/

omit [∀ a, NeZero (n a)] in
def abelianToMatrix (q : ℝ) (A : LinkArray n) : NonAbelianLinks n 1 :=
  fun a x => Matrix.of fun _ _ => gridLink q A a x

omit [∀ a, NeZero (n a)] in
theorem abelianToMatrix_unitary (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    IsUnitaryMat (abelianToMatrix q A a x) := by
  constructor <;>
  · ext i j
    fin_cases i; fin_cases j
    simp only [abelianToMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fin.sum_univ_one, Matrix.one_apply_eq, gridLink, fourierPhase_eq]
    first | exact rot_star_mul_self _ | (rw [mul_comm]; exact rot_star_mul_self _)

/-- Plakietka nieabelowa dla `N = 1` odtwarza dokładnie fazę strumienia `fourierPhase (q * flux A a b x)`. -/
theorem abelian_plaquette_eq_flux (q : ℝ) (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    plaquette (abelianToMatrix q A) a b x 0 0 = fourierPhase (q * flux A a b x) := by
  unfold plaquette abelianToMatrix
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_one,
    gridLink]
  rw [← phase_neg, ← phase_neg, ← SeedAlternatives.phase_add, ← SeedAlternatives.phase_add,
    ← SeedAlternatives.phase_add]
  congr 1
  unfold flux
  ring

theorem abelian_wilsonAction_eq_one_sub_cos (q : ℝ) (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    wilsonPlaquetteAction (abelianToMatrix q A) a b x = 1 - Real.cos (q * flux A a b x) := by
  unfold wilsonPlaquetteAction wilsonActionMat Matrix.trace Matrix.diag
  simp only [Nat.cast_one, Fin.sum_univ_one, abelian_plaquette_eq_flux, fourierPhase_eq,
    SeedCore.L0_Seed.rot]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

end LatticeGauge

/-! ### 4. Kanoniczna algebra `SU(3)` Gell-Manna na `Matrix (Fin 3) (Fin 3) ℂ` -/

def gellMann (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j =>
    match a.val, i.val, j.val with
    | 0, 0, 1 => 1 | 0, 1, 0 => 1
    | 1, 0, 1 => -Complex.I | 1, 1, 0 => Complex.I
    | 2, 0, 0 => 1 | 2, 1, 1 => -1
    | 3, 0, 2 => 1 | 3, 2, 0 => 1
    | 4, 0, 2 => -Complex.I | 4, 2, 0 => Complex.I
    | 5, 1, 2 => 1 | 5, 2, 1 => 1
    | 6, 1, 2 => -Complex.I | 6, 2, 1 => Complex.I
    | 7, 0, 0 => ((1 / Real.sqrt 3 : ℝ) : ℂ)
    | 7, 1, 1 => ((1 / Real.sqrt 3 : ℝ) : ℂ)
    | 7, 2, 2 => ((-2 / Real.sqrt 3 : ℝ) : ℂ)
    | _, _, _ => 0

theorem gellMann_hermitian (a : Fin 8) : (gellMann a)ᴴ = gellMann a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [gellMann, Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.conj_I]

theorem gellMann_traceless (a : Fin 8) : Matrix.trace (gellMann a) = 0 := by
  fin_cases a <;>
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, gellMann]
  ring

theorem gellMann_ortho (a b : Fin 8) :
    Matrix.trace (gellMann a * gellMann b) = if a = b then 2 else 0 := by
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_neg : ((-2 / Real.sqrt 3 : ℝ) : ℂ) = -2 * (Real.sqrt 3 : ℂ)⁻¹ := by push_cast; ring
  have hs3_sq_inv : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, ← Complex.ofReal_pow, hs3_sq]; norm_num
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
      gellMann, hs3_neg] <;> ring_nf
  rw [hs3_sq_inv]
  norm_num

/-- Kwadratowy Casimir fundamentalny `SU(3)`: `∑_{a=1}^8 (λ_a / 2)² = (4/3) I₃`. -/
theorem gellMann_casimir :
    (∑ a : Fin 8, (((1 / 2 : ℂ) • gellMann a) * ((1 / 2 : ℂ) • gellMann a))) =
      ((4 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hs3_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_neg : ((-2 / Real.sqrt 3 : ℝ) : ℂ) = -2 * (Real.sqrt 3 : ℂ)⁻¹ := by push_cast; ring
  have hs3_sq_inv : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, ← Complex.ofReal_pow, hs3_sq]; norm_num
  ext i j
  simp only [Matrix.sum_apply, Fin.sum_univ_eight, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [gellMann, hs3_neg] <;> ring_nf <;> simp only [Complex.I_sq, hs3_sq_inv] <;> ring

#print axioms wilsonActionMat_nonneg
#print axioms wilsonActionMat_eq_zero_iff
#print axioms plaquette_unitary
#print axioms plaquette_gauge_covariant
#print axioms wilsonPlaquetteAction_gauge_invariant
#print axioms abelian_plaquette_eq_flux
#print axioms abelian_wilsonAction_eq_one_sub_cos
#print axioms gellMann_hermitian
#print axioms gellMann_traceless
#print axioms gellMann_ortho
#print axioms gellMann_casimir

end SeedCore.L3_LatticeNonAbelian
