import SeedCore.L0_Seed
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# SeedCore.L0_SpinorLorentz — G1: kinematyka 3+1 z pary zespolonej Ziarna

Moduł korzysta wyłącznie z `L0_Seed` i Mathlib.

## Konstrukcja

* `hermOf p = p₀ τ₀ + p₁ τ₁ + p₂ τ₂ + p₃ τ₃`, gdzie `τ₀ = I₂` oraz `τ₁, τ₂, τ₃ = σx, σy, σz`
  (kolejność osi jak w `L5_SpinMagneticAndNoether.sigmaMat`). `det (hermOf p) = η(p, p)`
  z `η = diag(1, −1, −1, −1)` (`det_hermOf`).
* `lorentz M` to jawna macierz `4×4`:
  `Λ(M)_{μν} = ½ Re Tr(τ_μ M τ_ν M†)`.
  Działa na całym `ℝ^{1,3}`, a nie tylko na wektorach zerowych. Spełnia `M X(p) M† = X(Λ(M) p)`
  (`conj_hermOf`).

## Wyniki (bez dodatkowych założeń poza wskazanymi)

* `lorentz_mul`, `lorentz_one`, `lorentzHom`: homomorfizm monoidów `Mat₂(ℂ) → Mat₄(ℝ)`.
* `minkowski_lorentz`: `η(Λp, Λq) = |det M|² η(p, q)`.
* `lorentz_transpose_eta_mul`: `Λᵀ η Λ = |det M|² η`.
* `lorentz_zero_zero_trace`: `Λ₀₀ = ½ Re Tr(M M†)`.
* `norm_det_le_lorentz_zero_zero`: `Λ₀₀ ≥ |det M|`.
* `det_lorentz`: `det Λ(M) = |det M|⁴`. Dowód: `T Λ = (M ⊗ M̄) T` oraz `Matrix.det_kronecker`.
* `lorentz_mem_SOplus13`: dla `|det M| = 1` (w szczególności dla `SL(2,ℂ)`) mamy
  `Λᵀ η Λ = η`, `det Λ = 1` i `Λ₀₀ ≥ 1`, czyli `Λ(M) ∈ SO⁺(1,3)`.
  Nazwa SO⁺ jest uprawniona, bo `det Λ = +1` jest udowodnione formalnie.

## Wektor Ziarna

`seedVec u = (‖u‖², blochX u, Im blochC u, Re blochC u)`. W notacji `z₁ = u.1`, `z₂ = u.2` to
`(‖u‖², 2 Re(z₁ z̄₂), 2 Im(z̄₁ z₂), |z₁|² − |z₂|²)`.
* Kolejność osi przestrzennych: (σx, σy, σz).
* Wektor `(‖u‖², |z₁|²−|z₂|², 2Re(z̄₁z₂), 2Im(z̄₁z₂))` różni się od niego wyłącznie cykliczną
  permutacją osi przestrzennych. Ta permutacja nie zmienia `η`.

Własności wektora Ziarna:
* `hermOf_seedVec`: `X(p(u)) = 2 u u†`.
* `seedVec_null`: `η(p(u), p(u)) = 0`.
* `minkowski_seedVec`: `η(p(u), p(v)) = 2 |Ω(u, v)|²`.
* `seedVec_spinorAct`: `p(M u) = Λ(M) p(u)`. Kowariancja zachodzi dla każdego `M`, nie tylko dla `SL(2,ℂ)`.
* `minkowski_sum_seedVec`: `η(Σ p(u_i), Σ p(u_i)) = 2 Σ_{i,j} |Ω(u_i, u_j)|²`. Suma jest po
  parach uporządkowanych, czyli równa `4 Σ_{i<j} |Ω(u_i, u_j)|²`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L0_SpinorLorentz

open SeedCore L0_Seed Matrix
open scoped Kronecker ComplexConjugate

abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℂ
abbrev Vec4 : Type := Fin 4 → ℝ

/-! ### 1. Baza `τ_μ`, metryka i macierz hermitowska `X(p)` -/

/-- `τ₀ = I₂`, `τ₁ = σx`, `τ₂ = σy`, `τ₃ = σz`. -/
def tau : Fin 4 → Mat2 :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

def etaDiag : Fin 4 → ℝ := ![1, -1, -1, -1]

/-- Metryka Minkowskiego `η = diag(1, −1, −1, −1)`. -/
def eta : Matrix (Fin 4) (Fin 4) ℝ := diagonal etaDiag

/-- Forma Minkowskiego `η(p, q)`. -/
def minkowski (p q : Vec4) : ℝ := ∑ μ, etaDiag μ * p μ * q μ

theorem minkowski_explicit (p q : Vec4) :
    minkowski p q = p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3 := by
  simp [minkowski, etaDiag, Fin.sum_univ_four]
  ring

/-- `X(p) = Σ_μ p_μ τ_μ`. -/
def hermOf (p : Vec4) : Mat2 := ∑ μ, (p μ : ℂ) • tau μ

theorem hermOf_explicit (p : Vec4) :
    hermOf p = !![(p 0 : ℂ) + p 3, p 1 - Complex.I * p 2;
      p 1 + Complex.I * p 2, (p 0 : ℂ) - p 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermOf, tau, Fin.sum_univ_four] <;> ring

theorem det_hermOf (p : Vec4) : (hermOf p).det = (minkowski p p : ℂ) := by
  rw [hermOf_explicit, det_fin_two_of, minkowski_explicit]
  push_cast
  linear_combination ((p 2 : ℂ)) ^ 2 * Complex.I_sq

theorem hermOf_isHermitian (p : Vec4) : (hermOf p).IsHermitian := by
  rw [IsHermitian, hermOf_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, sub_eq_add_neg]

/-- Współrzędne `p_μ = ½ Re Tr(τ_μ X)`. -/
def coords (X : Mat2) : Vec4 := fun μ => (1 / 2 : ℝ) * (trace (tau μ * X)).re

theorem coords_hermOf (p : Vec4) : coords (hermOf p) = p := by
  rw [hermOf_explicit]
  ext μ
  fin_cases μ <;>
    simp [coords, tau, trace_fin_two] <;> ring

theorem hermOf_injective : Function.Injective hermOf := fun p q h => by
  rw [← coords_hermOf p, h, coords_hermOf]

theorem hermOf_coords {X : Mat2} (hX : X.IsHermitian) : hermOf (coords X) = X := by
  have h00 := congrArg Complex.im (hX.apply 0 0)
  have h11 := congrArg Complex.im (hX.apply 1 1)
  have h01r := congrArg Complex.re (hX.apply 0 1)
  have h01i := congrArg Complex.im (hX.apply 0 1)
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im] at h00 h11 h01r h01i
  rw [hermOf_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coords, tau, trace_fin_two, vecMul, dotProduct, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> linarith

theorem hermOf_single (ν : Fin 4) : hermOf (Pi.single ν 1) = tau ν := by
  simp [hermOf, Pi.single_apply]

/-! ### 2. Jawna macierz `Λ(M)` i jej własności -/

/-- `Λ(M)_{μν} = ½ Re Tr(τ_μ M τ_ν M†)`. -/
def lorentz (M : Mat2) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (1 / 2 : ℝ) * (trace (tau μ * M * tau ν * Mᴴ)).re

theorem lorentz_mulVec (M : Mat2) (p : Vec4) :
    lorentz M *ᵥ p = coords (M * hermOf p * Mᴴ) := by
  ext μ
  simp only [mulVec, dotProduct, lorentz, of_apply, coords, hermOf,
    Matrix.sum_mul, trace_sum, Complex.re_sum, Finset.mul_sum, Matrix.mul_smul,
    Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- **Własność definiująca:** `M X(p) M† = X(Λ(M) p)` dla każdego `p ∈ ℝ^{1,3}`. -/
theorem conj_hermOf (M : Mat2) (p : Vec4) :
    M * hermOf p * Mᴴ = hermOf (lorentz M *ᵥ p) := by
  rw [lorentz_mulVec, hermOf_coords (isHermitian_mul_mul_conjTranspose M (hermOf_isHermitian p))]

/-- Liniowość: `Λ(M)` jako odwzorowanie `ℝ`-liniowe całego `ℝ^{1,3}`. -/
def lorentzLin (M : Mat2) : Vec4 →ₗ[ℝ] Vec4 := Matrix.mulVecLin (lorentz M)

theorem lorentzLin_apply (M : Mat2) (p : Vec4) : lorentzLin M p = lorentz M *ᵥ p := rfl

theorem lorentz_mul (M N : Mat2) : lorentz (M * N) = lorentz M * lorentz N := by
  rw [ext_iff_mulVec]
  intro p
  apply hermOf_injective
  rw [← conj_hermOf, ← mulVec_mulVec, ← conj_hermOf, ← conj_hermOf, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem lorentz_one : lorentz 1 = 1 := by
  rw [ext_iff_mulVec]
  intro p
  apply hermOf_injective
  rw [← conj_hermOf, one_mulVec, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Homomorfizm monoidów `M ↦ Λ(M)`. -/
def lorentzHom : Mat2 →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun := lorentz
  map_one' := lorentz_one
  map_mul' := lorentz_mul

theorem minkowski_lorentz_self (M : Mat2) (p : Vec4) :
    minkowski (lorentz M *ᵥ p) (lorentz M *ᵥ p) = ‖M.det‖ ^ 2 * minkowski p p := by
  apply Complex.ofReal_injective
  rw [← det_hermOf, ← conj_hermOf, det_mul, det_mul, det_conjTranspose, det_hermOf,
    Complex.star_def, mul_comm (M.det), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem minkowski_lorentz (M : Mat2) (p q : Vec4) :
    minkowski (lorentz M *ᵥ p) (lorentz M *ᵥ q) = ‖M.det‖ ^ 2 * minkowski p q := by
  have hpp := minkowski_lorentz_self M p
  have hqq := minkowski_lorentz_self M q
  have hpq := minkowski_lorentz_self M (p + q)
  rw [mulVec_add] at hpq
  simp only [minkowski_explicit, Pi.add_apply] at hpp hqq hpq ⊢
  linear_combination (hpq - hpp - hqq) / 2

/-- `Λᵀ η Λ = |det M|² η`. -/
theorem lorentz_transpose_eta_mul (M : Mat2) :
    (lorentz M)ᵀ * eta * lorentz M = (‖M.det‖ ^ 2) • eta := by
  ext μ ν
  have h := minkowski_lorentz M (Pi.single μ 1) (Pi.single ν 1)
  rw [mulVec_single_one, mulVec_single_one] at h
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowski_explicit, eta, Matrix.mul_apply, Fin.sum_univ_four, etaDiag, diagonal_apply] at h ⊢ <;>
    linear_combination h

theorem lorentz_preserves_eta {M : Mat2} (hM : ‖M.det‖ = 1) :
    (lorentz M)ᵀ * eta * lorentz M = eta := by
  rw [lorentz_transpose_eta_mul, hM, one_pow, one_smul]

theorem tau_zero : tau 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `Λ₀₀ = ½ Re Tr(M M†)`. -/
theorem lorentz_zero_zero_trace (M : Mat2) :
    lorentz M 0 0 = (1 / 2 : ℝ) * (trace (M * Mᴴ)).re := by
  rw [lorentz, of_apply, tau_zero, Matrix.one_mul, Matrix.mul_one]

theorem lorentz_zero_zero (M : Mat2) :
    lorentz M 0 0 = (‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2) / 2 := by
  rw [lorentz_zero_zero_trace]
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.add_re,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- `Λ₀₀ ≥ |det M|`; w szczególności `Λ₀₀ > 0` dla `M` odwracalnej. -/
theorem norm_det_le_lorentz_zero_zero (M : Mat2) : ‖M.det‖ ≤ lorentz M 0 0 := by
  rw [lorentz_zero_zero, det_fin_two]
  have h1 := norm_sub_le (M 0 0 * M 1 1) (M 0 1 * M 1 0)
  rw [norm_mul, norm_mul] at h1
  nlinarith [sq_nonneg (‖M 0 0‖ - ‖M 1 1‖), sq_nonneg (‖M 0 1‖ - ‖M 1 0‖)]

theorem lorentz_zero_zero_pos {M : Mat2} (hM : M.det ≠ 0) : 0 < lorentz M 0 0 :=
  lt_of_lt_of_le (norm_pos_iff.mpr hM) (norm_det_le_lorentz_zero_zero M)

/-! ### 3. Wyznacznik `det Λ(M) = |det M|⁴` -/

/-- Macierz przejścia `T_{(i,j), ν} = (τ_ν)_{ij}`. -/
def tauFrame : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ := fun x ν => tau ν x.1 x.2

theorem tauFrame_mul_lorentz (M : Mat2) :
    tauFrame * Complex.ofRealHom.mapMatrix (lorentz M) =
      (M ⊗ₖ M.map (starRingEnd ℂ)) * tauFrame := by
  ext x ν
  obtain ⟨i, j⟩ := x
  have key := congrArg (fun X : Mat2 => X i j) (conj_hermOf M (Pi.single ν 1))
  simp only [hermOf_single, mulVec_single_one] at key
  simp only [Matrix.mul_apply, tauFrame, RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe,
    kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
    conjTranspose_apply, hermOf, Matrix.add_apply, Matrix.smul_apply, col_apply, smul_eq_mul,
    Complex.star_def] at key ⊢
  linear_combination -key

/-- Pomocnicza bijekcja indeksów `Fin 4 ≃ Fin 2 × Fin 2` (jej postać jest nieistotna). -/
def idx : Fin 4 ≃ Fin 2 × Fin 2 := (Fintype.equivFinOfCardEq (by simp)).symm

def tauSq : Matrix (Fin 4) (Fin 4) ℂ := tauFrame.submatrix idx id

theorem tau_gram (μ ν : Fin 4) :
    ∑ x : Fin 2 × Fin 2, star (tau μ x.1 x.2) * tau ν x.1 x.2 = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [tau, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

theorem tauSq_gram : tauSqᴴ * tauSq = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext μ ν
  simp only [Matrix.mul_apply, conjTranspose_apply, tauSq, submatrix_apply, id, tauFrame,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Equiv.sum_comp idx (fun x => star (tau μ x.1 x.2) * tau ν x.1 x.2), tau_gram]
  split_ifs <;> simp

theorem det_tauSq_ne_zero : tauSq.det ≠ 0 := by
  intro h
  have := congrArg det tauSq_gram
  rw [det_mul, det_conjTranspose, h, mul_zero, det_smul, det_one] at this
  norm_num at this

/-- **`det Λ(M) = |det M|⁴`.** -/
theorem det_lorentz (M : Mat2) : (lorentz M).det = ‖M.det‖ ^ 4 := by
  have hT : tauSq * Complex.ofRealHom.mapMatrix (lorentz M) =
      (M ⊗ₖ M.map (starRingEnd ℂ)).submatrix idx idx * tauSq := by
    ext μ ν
    have h := congrFun (congrFun (tauFrame_mul_lorentz M) (idx μ)) ν
    simp only [Matrix.mul_apply, submatrix_apply, id, tauSq] at h ⊢
    rw [h]
    exact (Equiv.sum_comp idx
      (fun x => (M ⊗ₖ M.map (starRingEnd ℂ)) (idx μ) x * tauFrame x ν)).symm
  have e1 : det (Complex.ofRealHom.mapMatrix (lorentz M)) = ((lorentz M).det : ℂ) :=
    (RingHom.map_det _ _).symm
  have e2 : det (M.map (starRingEnd ℂ)) = conj (det M) :=
    (RingHom.map_det (starRingEnd ℂ) M).symm
  have hdet := congrArg det hT
  rw [det_mul, det_mul, det_submatrix_equiv_self, det_kronecker, e1, e2] at hdet
  simp only [Fintype.card_fin] at hdet
  have hc := mul_left_cancel₀ det_tauSq_ne_zero (hdet.trans (mul_comm _ _))
  apply Complex.ofReal_injective
  rw [hc, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-! ### 4. `SO⁺(1,3)` -/

/-- Właściwa ortochroniczna grupa Lorentza `SO⁺(1,3)`: `Lᵀ η L = η`, `det L = 1`, `L₀₀ ≥ 1`. -/
def IsSOPlus13 (L : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Lᵀ * eta * L = eta ∧ L.det = 1 ∧ 1 ≤ L 0 0

/-- **G1:** dla `|det M| = 1` mamy `Λ(M) ∈ SO⁺(1,3)` (udowodnione `det Λ = +1`). -/
theorem lorentz_mem_SOplus13 {M : Mat2} (hM : ‖M.det‖ = 1) : IsSOPlus13 (lorentz M) :=
  ⟨lorentz_preserves_eta hM, by rw [det_lorentz, hM, one_pow],
    hM ▸ norm_det_le_lorentz_zero_zero M⟩

/-- **G1 dla `SL(2,ℂ)`.** -/
theorem lorentz_SL2C_mem_SOplus13 {M : Mat2} (hM : M.det = 1) : IsSOPlus13 (lorentz M) :=
  lorentz_mem_SOplus13 (by rw [hM, norm_one])

/-! ### 5. Wektor Ziarna `p(u)` -/

/-- `p(u) = (‖u‖², blochX u, Im blochC u, Re blochC u)`. Osie przestrzenne mają kolejność (σx, σy, σz). -/
def seedVec (u : SeedPair) : Vec4 := ![normSq u, blochX u, (blochC u).im, (blochC u).re]

/-- Działanie macierzy `M` na parze Ziarna (to samo co `linearStep` z wpisami `M`). -/
def spinorAct (M : Mat2) (u : SeedPair) : SeedPair :=
  linearStep (M 0 0) (M 0 1) (M 1 0) (M 1 1) u

theorem seedVec_zero (u : SeedPair) : seedVec u 0 = normSq u := rfl
theorem seedVec_one (u : SeedPair) : seedVec u 1 = blochX u := rfl
theorem seedVec_two (u : SeedPair) : seedVec u 2 = (blochC u).im := rfl
theorem seedVec_three (u : SeedPair) : seedVec u 3 = (blochC u).re := rfl

theorem normSq_re_im (u : SeedPair) :
    normSq u = u.1.re ^ 2 + u.1.im ^ 2 + u.2.re ^ 2 + u.2.im ^ 2 := by
  simp only [normSq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- `X(p(u)) = 2 u u†`. -/
theorem hermOf_seedVec (u : SeedPair) :
    hermOf (seedVec u) = !![2 * (u.1 * star u.1), 2 * (u.1 * star u.2);
      2 * (u.2 * star u.1), 2 * (u.2 * star u.2)] := by
  rw [hermOf_explicit, seedVec_zero, seedVec_one, seedVec_two, seedVec_three, normSq_re_im]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [blochX, blochC, -Complex.ofReal_pow] <;> ring

theorem hermOf_seedVec_spinorAct (M : Mat2) (u : SeedPair) :
    hermOf (seedVec (spinorAct M u)) = M * hermOf (seedVec u) * Mᴴ := by
  rw [hermOf_seedVec, hermOf_seedVec]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinorAct, linearStep, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;> ring

/-- **Kowariancja:** `p(M u) = Λ(M) p(u)` dla każdego `M`. -/
theorem seedVec_spinorAct (M : Mat2) (u : SeedPair) :
    seedVec (spinorAct M u) = lorentz M *ᵥ seedVec u :=
  hermOf_injective (by rw [hermOf_seedVec_spinorAct, conj_hermOf])

/-- `η(p(u), p(v)) = 2 |Ω(u, v)|²`. -/
theorem minkowski_seedVec (u v : SeedPair) :
    minkowski (seedVec u) (seedVec v) = 2 * ‖canonicalWedge u v‖ ^ 2 := by
  simp only [minkowski_explicit, seedVec_zero, seedVec_one, seedVec_two, seedVec_three,
    normSq_re_im, blochX, blochC, canonicalWedge, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- `p(u)` jest wektorem zerowym. -/
theorem seedVec_null (u : SeedPair) : minkowski (seedVec u) (seedVec u) = 0 := by
  rw [minkowski_seedVec, wedge_self_zero, norm_zero]
  ring

/-- Niezmienniczość `η(p(Mu), p(Mv)) = |det M|² η(p(u), p(v))`. Dla `SL(2,ℂ)` jest to równość. -/
theorem minkowski_seedVec_spinorAct (M : Mat2) (u v : SeedPair) :
    minkowski (seedVec (spinorAct M u)) (seedVec (spinorAct M v)) =
      ‖M.det‖ ^ 2 * minkowski (seedVec u) (seedVec v) := by
  rw [seedVec_spinorAct, seedVec_spinorAct, minkowski_lorentz]

theorem minkowski_sum (ι : Type*) [Fintype ι] (p q : ι → Vec4) :
    minkowski (∑ i, p i) (∑ j, q j) = ∑ i, ∑ j, minkowski (p i) (q j) := by
  calc minkowski (∑ i, p i) (∑ j, q j)
      = ∑ μ, ∑ j, ∑ i, etaDiag μ * p i μ * q j μ := by
        simp only [minkowski, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ j, ∑ μ, ∑ i, etaDiag μ * p i μ * q j μ := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ μ, etaDiag μ * p i μ * q j μ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ μ, etaDiag μ * p i μ * q j μ := Finset.sum_comm
    _ = ∑ i, ∑ j, minkowski (p i) (q j) := rfl

/-- `η(Σ p(u_i), Σ p(u_i)) = 2 Σ_{i,j} |Ω(u_i, u_j)|²`, czyli `4 Σ_{i<j} |Ω(u_i, u_j)|²`. -/
theorem minkowski_sum_seedVec {ι : Type*} [Fintype ι] (f : ι → SeedPair) :
    minkowski (∑ i, seedVec (f i)) (∑ i, seedVec (f i)) =
      2 * ∑ i, ∑ j, ‖canonicalWedge (f i) (f j)‖ ^ 2 := by
  rw [minkowski_sum]
  simp only [minkowski_seedVec, Finset.mul_sum]

end SeedCore.L0_SpinorLorentz

#print axioms SeedCore.L0_SpinorLorentz.conj_hermOf
#print axioms SeedCore.L0_SpinorLorentz.lorentz_mul
#print axioms SeedCore.L0_SpinorLorentz.lorentz_transpose_eta_mul
#print axioms SeedCore.L0_SpinorLorentz.det_lorentz
#print axioms SeedCore.L0_SpinorLorentz.lorentz_mem_SOplus13
#print axioms SeedCore.L0_SpinorLorentz.seedVec_spinorAct
#print axioms SeedCore.L0_SpinorLorentz.minkowski_seedVec
#print axioms SeedCore.L0_SpinorLorentz.minkowski_sum_seedVec
