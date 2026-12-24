import SeedCore.L3_LatticeNonAbelian
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# SeedCore.L5_SU3YangMillsDynamics — Pełna nieabelowa dynamika Koguta–Susskinda `SU(3)`

Fala 6 — formalnie domyka cel formalizacyjny `SU3YangMillsWellPosedGate` z Fali 4c
na DOWOLNYM 3-torusie `Sites n` (bez `sorry`, bez nowych aksjomatów):

1. **Geometria i siła Ampère'a–Yanga–Millsa (`IsSU3Mat`, `ymHamiltonian`, `ymStapleSum`, `ymForce`, `ymGauss`, `SU3YangMillsDynamics`):**
   - `ymForce_hermitian` i `ymForce_traceless`: siła `ymForce U a x` zawsze leży w algebrze Liego `su(3)`.
2. **Wzór Jacobiego dla `3×3` (`det_fin3_deriv_eq_trace_mul_det`):**
   `∂_t U = A U ⇒ ∂_t (det U) = (trace A) · (det U)`, dający dokładne zachowanie `det U(t) = 1`.
3. **Ścisłe prawa zachowania wzdłuż `SU3YangMillsDynamics`:**
   - `su3YM_energy_conserved`: `ymHamiltonian (U t) (E t) = ymHamiltonian (U 0) (E 0)`.
   - `su3YM_gauss_conserved`: `ymGauss (U t) (E t) x = ymGauss (U 0) (E 0) x`.
4. **Lokalna kowariancja cechowania `SU(3)` (`su3YM_gauge_covariant`):**
   dla dowolnego statycznego pola cechowania `G : Sites n → SU(3)` transformacja
   `U_a(x) ↦ G(x) U_a(x) G(x+a)ᴴ`, `E_a(x) ↦ G(x) E_a(x) G(x)ᴴ` zachowuje `SU3YangMillsDynamics`,
   `ymHamiltonian` i kowariantnie transformuje `ymGauss`.
5. **Globalne istnienie i jednoznaczność (`su3YM_global_well_posed`):**
   dla KAŻDYCH danych początkowych `(U₀, E₀)` w `SU(3) × su(3)` istnieje dokładnie jedno globalne
   rozwiązanie na całym `ℝ` (niezależne od czasu ograniczenie a priori `R₀ = max 1 √(2 H₀)`
   ze zwartości `SU(3)` i koercywności `ymHamiltonian` — bez Grönwalla).
6. **Konstruktywny świadek nieabelowy (`su3YM_nonabelian_witness`):**
   całkowitoliczbowe macierze `SO(3) ⊂ SU(3)` dające rozwiązanie globalne z `ymGauss = 0`,
   `[U_0, U_1] ≠ 0`, `[E_0, U_0] ≠ 0` i `wilsonPlaquetteAction = 3 > 0`.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L5_SU3YangMillsDynamics

open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L3_LatticeNonAbelian
open Matrix Set Filter
open scoped BigOperators Topology NNReal

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

private theorem site_after_before (a : Fin 3) (x : Sites n) : after a (before a x) = x :=
  (translation (n := n) a).apply_symm_apply x

/-! ### 1. Definicje grupy `SU(3)`, hamiltonianu, siły i równań Koguta–Susskinda -/

/-- Warunek przynależności do grupy `SU(3)` (`Uᴴ U = 1 ∧ U Uᴴ = 1 ∧ det U = 1`). -/
def IsSU3Mat (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  IsUnitaryMat U ∧ Matrix.det U = 1

/-- Dyskretny hamiltonian Koguta–Susskinda dla nieabelowego pola `SU(3)` na `Sites n`. -/
def ymHamiltonian (U : NonAbelianLinks n 3)
    (E : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (∑ a : Fin 3, ∑ x : Sites n, (Matrix.trace (E a x * E a x)).re) / 2 +
  (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, wilsonPlaquetteAction U a b x) / 2

/-- Suma zszywek plakietkowych otaczających łącze `(a, x)` dla hamiltonianu `ymHamiltonian`. -/
def ymStapleSum (U : NonAbelianLinks n 3) (a : Fin 3) (x : Sites n) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ b : Fin 3,
    (plaquette U a b x +
      U a x * (U b (after a (before b x)))ᴴ * (U a (before b x))ᴴ * U b (before b x))

/-- Rzut macierzy na algebrę Liego `su(3)` (bezśladowe macierze hermitowskie):
`H = (-i/2)(M - Mᴴ)`, wynik `H - (tr H / 3) I₃`. -/
def su3Proj (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let H := (-Complex.I / 2) • (M - Mᴴ)
  H - (Matrix.trace H / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

/-- Dokładna nieabelowa siła Ampère'a–Yanga–Millsa `∂_t E_a(x) = ymForce U a x`. -/
def ymForce (U : NonAbelianLinks n 3) (a : Fin 3) (x : Sites n) : Matrix (Fin 3) (Fin 3) ℂ :=
  su3Proj (ymStapleSum U a x)

/-- Nieabelowy operator Gaussa `G(x) = ∑_a (E_a(x) - U_a(x-a)ᴴ E_a(x-a) U_a(x-a))`. -/
def ymGauss (U : NonAbelianLinks n 3)
    (E : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)
    (x : Sites n) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ a : Fin 3, (E a x - (U a (before a x))ᴴ * E a (before a x) * U a (before a x))

/-- Pełny układ równań ruchu Koguta–Susskinda `SU(3)` na `Sites n`. -/
def SU3YangMillsDynamics (U : ℝ → NonAbelianLinks n 3)
    (E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∀ t a x, IsSU3Mat (U t a x)) ∧
  (∀ t a x, (E t a x)ᴴ = E t a x ∧ Matrix.trace (E t a x) = 0) ∧
  (∀ t a x i j,
    HasDerivAt (fun s => U s a x i j) ((-Complex.I) * (E t a x * U t a x) i j) t) ∧
  (∀ t a x i j,
    HasDerivAt (fun s => E s a x i j) (ymForce (U t) a x i j) t)

/-! ### 2. Podstawowe własności algebraiczne `su3Proj`, `ymForce` i pochodnych macierzy -/

omit [∀ a, NeZero (n a)] in
private theorem star_trace_eq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    star (Matrix.trace M) = Matrix.trace Mᴴ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, star_sum]

omit [∀ a, NeZero (n a)] in
theorem su3Proj_hermitian (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (su3Proj M)ᴴ = su3Proj M := by
  unfold su3Proj
  set H : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I / 2) • (M - Mᴴ)
  have hH : Hᴴ = H := by
    ext i j
    simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, star_mul', star_sub, star_div₀, star_neg, Complex.star_def,
      Complex.conj_I, star_ofNat, Complex.conj_conj]
    ring
  have htr : star (Matrix.trace H) = Matrix.trace H := by
    rw [star_trace_eq, hH]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    star_sub, star_mul', star_div₀, star_ofNat, htr]
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = 1 := Matrix.conjTranspose_one
  have hHji : star (H j i) = H i j := by
    have := congrFun (congrFun hH i) j
    simpa [Matrix.conjTranspose_apply] using this
  have h1ji : star ((1 : Matrix (Fin 3) (Fin 3) ℂ) j i) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
    have := congrFun (congrFun h1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hHji, h1ji]

omit [∀ a, NeZero (n a)] in
theorem su3Proj_traceless (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.trace (su3Proj M) = 0 := by
  unfold su3Proj
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat]
  ring

theorem ymForce_hermitian (U : NonAbelianLinks n 3) (a : Fin 3) (x : Sites n) :
    (ymForce U a x)ᴴ = ymForce U a x :=
  su3Proj_hermitian _

theorem ymForce_traceless (U : NonAbelianLinks n 3) (a : Fin 3) (x : Sites n) :
    Matrix.trace (ymForce U a x) = 0 :=
  su3Proj_traceless _

omit [∀ a, NeZero (n a)] in
theorem su3Proj_add (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    su3Proj (M₁ + M₂) = su3Proj M₁ + su3Proj M₂ := by
  unfold su3Proj
  ext i j
  simp only [Matrix.conjTranspose_add, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

omit [∀ a, NeZero (n a)] in
theorem su3Proj_sub (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    su3Proj (M₁ - M₂) = su3Proj M₁ - su3Proj M₂ := by
  unfold su3Proj
  ext i j
  simp only [Matrix.conjTranspose_sub, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

omit [∀ a, NeZero (n a)] in
theorem su3Proj_zero : su3Proj 0 = 0 := by
  unfold su3Proj
  ext i j
  simp

omit [∀ a, NeZero (n a)] in
theorem su3Proj_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 3) (Fin 3) ℂ) :
    su3Proj (∑ k ∈ s, f k) = ∑ k ∈ s, su3Proj (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [su3Proj_zero]
  | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, su3Proj_add, ih]

omit [∀ a, NeZero (n a)] in
theorem su3Proj_of_hermitian {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Mᴴ = M) :
    su3Proj M = 0 := by
  unfold su3Proj
  simp only [hM, sub_self, smul_zero, Matrix.trace_zero, zero_div, zero_smul]

omit [∀ a, NeZero (n a)] in
theorem su3Proj_conj_unitary {V M : Matrix (Fin 3) (Fin 3) ℂ} (hV : IsUnitaryMat V) :
    Vᴴ * su3Proj M * V = su3Proj (Vᴴ * M * V) := by
  have htr_conj (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix.trace (Vᴴ * X * V) = Matrix.trace X := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV.2, Matrix.one_mul]
  have h1 : (Vᴴ * M * V)ᴴ = Vᴴ * Mᴴ * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
  unfold su3Proj
  dsimp only
  rw [h1]
  have hsub : Vᴴ * (M - Mᴴ) * V = Vᴴ * M * V - Vᴴ * Mᴴ * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hH : (-Complex.I / 2) • (Vᴴ * M * V - Vᴴ * Mᴴ * V) =
      Vᴴ * ((-Complex.I / 2) • (M - Mᴴ)) * V := by
    rw [← hsub, Matrix.mul_smul, Matrix.smul_mul]
  rw [hH, htr_conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV.1]

omit [∀ a, NeZero (n a)] in
private theorem hasDerivAt_mat_mul {A B : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {dA dB : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (dA i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (dB i j) t) (i j : Fin 3) :
    HasDerivAt (fun s => (A s * B s) i j) ((dA * B t + A t * dB) i j) t := by
  have hfun : (fun s => (A s * B s) i j) = fun s => ∑ k : Fin 3, A s i k * B s k j := by
    funext s; rfl
  rw [hfun]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA i k).mul (hB k j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

omit [∀ a, NeZero (n a)] in
private theorem hasDerivAt_mat_conjTranspose {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {dA : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (dA i j) t) (i j : Fin 3) :
    HasDerivAt (fun s => (A s)ᴴ i j) (dAᴴ i j) t :=
  (hA j i).star

omit [∀ a, NeZero (n a)] in
private theorem hasDerivAt_mat_trace {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {dA : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (dA i j) t) :
    HasDerivAt (fun s => Matrix.trace (A s)) (Matrix.trace dA) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hA i i

omit [∀ a, NeZero (n a)] in
/-- **Wzór Jacobiego dla macierzy `3×3`:**
jeśli `∂_t U = A U`, to `∂_t (det U) = (trace A) * det U`. -/
theorem det_fin3_deriv_eq_trace_mul_det {U : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {A : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (hU : ∀ i j, HasDerivAt (fun s => U s i j) ((A * U t) i j) t) :
    HasDerivAt (fun s => Matrix.det (U s)) (Matrix.trace A * Matrix.det (U t)) t := by
  have hfun : (fun s => Matrix.det (U s)) = fun s =>
      U s 0 0 * U s 1 1 * U s 2 2 - U s 0 0 * U s 1 2 * U s 2 1 -
      U s 0 1 * U s 1 0 * U s 2 2 + U s 0 1 * U s 1 2 * U s 2 0 +
      U s 0 2 * U s 1 0 * U s 2 1 - U s 0 2 * U s 1 1 * U s 2 0 := by
    funext s; exact Matrix.det_fin_three (U s)
  rw [hfun, Matrix.det_fin_three]
  have hd :=
    (((((((hU 0 0).mul (hU 1 1)).mul (hU 2 2)).sub (((hU 0 0).mul (hU 1 2)).mul (hU 2 1))).sub
      (((hU 0 1).mul (hU 1 0)).mul (hU 2 2))).add (((hU 0 1).mul (hU 1 2)).mul (hU 2 0))).add
      (((hU 0 2).mul (hU 1 0)).mul (hU 2 1))).sub (((hU 0 2).mul (hU 1 1)).mul (hU 2 0))
  refine hd.congr_deriv ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Pi.mul_apply]
  ring

/-! ### 3. Ścisłe zachowanie hamiltonianu `ymHamiltonian` -/

omit [∀ a, NeZero (n a)] in
private theorem re_trace_mul_su3Proj {E M : Matrix (Fin 3) (Fin 3) ℂ}
    (hEh : Eᴴ = E) (hEtr : Matrix.trace E = 0) :
    (Matrix.trace (E * su3Proj M)).re = (Matrix.trace (E * M)).im := by
  unfold su3Proj
  set H : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I / 2) • (M - Mᴴ)
  have htr1 : Matrix.trace (E * (H - (Matrix.trace H / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) =
      Matrix.trace (E * H) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul E (Matrix.trace H / 3), Matrix.mul_one,
      Matrix.trace_smul, hEtr, smul_zero, sub_zero]
  rw [htr1]
  have htr2 : Matrix.trace (E * H) =
      (-Complex.I / 2) * (Matrix.trace (E * M) - star (Matrix.trace (E * M))) := by
    have hconj : Matrix.trace (E * Mᴴ) = star (Matrix.trace (E * M)) := by
      rw [star_trace_eq, Matrix.conjTranspose_mul, hEh, Matrix.trace_mul_comm]
    simp only [H, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
      hconj]
  rw [htr2]
  simp only [Complex.star_def, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

omit [∀ a, NeZero (n a)] in
private theorem re_trace_negI_mul {E M : Matrix (Fin 3) (Fin 3) ℂ} :
    (Matrix.trace ((-Complex.I) • (E * M))).re = (Matrix.trace (E * M)).im := by
  rw [Matrix.trace_smul, smul_eq_mul]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

omit [∀ a, NeZero (n a)] in
private theorem re_trace_posI_mul_conj {E M : Matrix (Fin 3) (Fin 3) ℂ} (hEh : Eᴴ = E) :
    (Matrix.trace (Complex.I • (E * Mᴴ))).re = (Matrix.trace (E * M)).im := by
  have hconj : Matrix.trace (E * Mᴴ) = star (Matrix.trace (E * M)) := by
    rw [star_trace_eq, Matrix.conjTranspose_mul, hEh, Matrix.trace_mul_comm]
  rw [Matrix.trace_smul, smul_eq_mul, hconj]
  simp only [Complex.star_def, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_im]
  ring

/-- **Punktowa pochodna hamiltonianu Koguta–Susskinda wynosi dokładnie `0`:**
nie wymaga nawet unitarności `U(t)`, wystarczy `Eᴴ = E`, `trace E = 0` i równania ruchu. -/
theorem su3YM_hamiltonian_hasDerivAt_zero
    {U : ℝ → NonAbelianLinks n 3}
    {E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
    (hEh : ∀ a x, (E t a x)ᴴ = E t a x)
    (hEtr : ∀ a x, Matrix.trace (E t a x) = 0)
    (hU : ∀ a x i j,
      HasDerivAt (fun s => U s a x i j) ((-Complex.I) * (E t a x * U t a x) i j) t)
    (hE : ∀ a x i j,
      HasDerivAt (fun s => E s a x i j) (ymForce (U t) a x i j) t) :
    HasDerivAt (fun s => ymHamiltonian (U s) (E s)) 0 t := by
  have hre {f : ℝ → ℂ} {v : ℂ} (hf : HasDerivAt f v t) :
      HasDerivAt (fun s => (f s).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  -- 1. Pochodna członu elektrycznego
  have hElec :
      HasDerivAt (fun s => (∑ a : Fin 3, ∑ x : Sites n, (Matrix.trace (E s a x * E s a x)).re) / 2)
        (∑ a : Fin 3, ∑ x : Sites n, (Matrix.trace (E t a x * ymStapleSum (U t) a x)).im) t := by
    have hpt (a : Fin 3) (x : Sites n) :
        HasDerivAt (fun s => (Matrix.trace (E s a x * E s a x)).re)
          (2 * (Matrix.trace (E t a x * ymStapleSum (U t) a x)).im) t := by
      have hm := hasDerivAt_mat_mul (hE a x) (hE a x)
      refine (hre (hasDerivAt_mat_trace hm)).congr_deriv ?_
      rw [Matrix.trace_add, Matrix.trace_mul_comm (ymForce (U t) a x) (E t a x), Complex.add_re]
      have h1 := re_trace_mul_su3Proj (M := ymStapleSum (U t) a x) (hEh a x) (hEtr a x)
      unfold ymForce
      linarith
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hpt a x).div_const 2
    refine hsum.congr_deriv ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- 2. Pochodna członu magnetycznego (4 wyrazy plakietki)
  let dU : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ :=
    fun a x => (-Complex.I) • (E t a x * U t a x)
  have hdU (a : Fin 3) (x : Sites n) (i j : Fin 3) :
      HasDerivAt (fun s => U s a x i j) (dU a x i j) t := hU a x i j
  have hPlaq (a b : Fin 3) (x : Sites n) :
      HasDerivAt (fun s => wilsonPlaquetteAction (U s) a b x)
        (-((Matrix.trace (dU a x * U t b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ)).re +
           (Matrix.trace (U t a x * dU b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ)).re +
           (Matrix.trace (U t a x * U t b (after a x) * (dU a (after b x))ᴴ * (U t b x)ᴴ)).re +
           (Matrix.trace (U t a x * U t b (after a x) * (U t a (after b x))ᴴ * (dU b x)ᴴ)).re)) t := by
    have hfun : (fun s => wilsonPlaquetteAction (U s) a b x) =
        fun s => (3 : ℝ) - (Matrix.trace (plaquette (U s) a b x)).re := by
      funext s; unfold wilsonPlaquetteAction wilsonActionMat; norm_num
    rw [hfun]
    have h12 := hasDerivAt_mat_mul (hdU a x) (hdU b (after a x))
    have h3 := hasDerivAt_mat_conjTranspose (hdU a (after b x))
    have h4 := hasDerivAt_mat_conjTranspose (hdU b x)
    have h123 := hasDerivAt_mat_mul h12 h3
    have h1234 := hasDerivAt_mat_mul h123 h4
    refine ((hre (hasDerivAt_mat_trace h1234)).const_sub (3 : ℝ)).congr_deriv ?_
    simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have hMag :
      HasDerivAt
        (fun s => (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, wilsonPlaquetteAction (U s) a b x) / 2)
        (-(∑ a : Fin 3, ∑ x : Sites n, (Matrix.trace (E t a x * ymStapleSum (U t) a x)).im)) t := by
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hPlaq a b x).div_const 2
    refine hsum.congr_deriv ?_
    let Sfwd : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
      (Matrix.trace (E t a x * plaquette (U t) a b x)).im
    let Sbwd : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
      (Matrix.trace (E t a x *
        (U t a x * (U t b (after a (before b x)))ᴴ * (U t a (before b x))ᴴ * U t b (before b x)))).im
    have hStot : (∑ a : Fin 3, ∑ x : Sites n, (Matrix.trace (E t a x * ymStapleSum (U t) a x)).im) =
        Sfwd + Sbwd := by
      simp only [ymStapleSum, Matrix.mul_sum, Matrix.trace_sum, Complex.im_sum, Matrix.mul_add,
        Matrix.trace_add, Complex.add_im, Finset.sum_add_distrib]
      congr 1 <;>
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have hs1 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
          (Matrix.trace (dU a x * U t b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ)).re) = Sfwd := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun x _ => ?_
      have heq : dU a x * U t b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ =
          (-Complex.I) • (E t a x * plaquette (U t) a b x) := by
        simp only [dU, plaquette, Matrix.smul_mul, Matrix.mul_assoc]
      rw [heq, re_trace_negI_mul]
    have hs4 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
          (Matrix.trace (U t a x * U t b (after a x) * (U t a (after b x))ᴴ * (dU b x)ᴴ)).re) = Sfwd := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun x _ => ?_
      have hdUdag : (dU a x)ᴴ = Complex.I • ((U t a x)ᴴ * E t a x) := by
        simp only [dU, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hEh a x,
          star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      have hPdag : (plaquette (U t) a b x)ᴴ = plaquette (U t) b a x := by
        simp only [plaquette, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have htr : Matrix.trace (U t b x * U t a (after b x) * (U t b (after a x))ᴴ * (dU a x)ᴴ) =
          Matrix.trace (Complex.I • (E t a x * (plaquette (U t) a b x)ᴴ)) := by
        rw [hdUdag, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.trace_smul, Matrix.trace_smul,
            Matrix.trace_mul_comm _ (E t a x), hPdag]
        simp only [plaquette, Matrix.mul_assoc]
      rw [htr, re_trace_posI_mul_conj (hEh a x)]
    have hs3 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
          (Matrix.trace (U t a x * U t b (after a x) * (dU a (after b x))ᴴ * (U t b x)ᴴ)).re) = Sbwd := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Equiv.sum_comp (translation (n := n) b).symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (Matrix.trace (U t a (before b x) * U t b (after a (before b x)) *
        (dU a (after b (before b x)))ᴴ * (U t b (before b x))ᴴ)).re = _
      rw [site_after_before]
      have hdUdag : (dU a x)ᴴ = Complex.I • ((U t a x)ᴴ * E t a x) := by
        simp only [dU, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hEh a x,
          star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      let Q : Matrix (Fin 3) (Fin 3) ℂ :=
        U t a x * (U t b (after a (before b x)))ᴴ * (U t a (before b x))ᴴ * U t b (before b x)
      have hQdag : Qᴴ = (U t b (before b x))ᴴ * U t a (before b x) *
          U t b (after a (before b x)) * (U t a x)ᴴ := by
        simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have htr : Matrix.trace (U t a (before b x) * U t b (after a (before b x)) *
            (dU a x)ᴴ * (U t b (before b x))ᴴ) =
          Matrix.trace (Complex.I • (E t a x * Qᴴ)) := by
        rw [hdUdag, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
        congr 1
        rw [hQdag, Matrix.trace_mul_comm (E t a x)]
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (U t b (before b x))ᴴ]
        simp only [Matrix.mul_assoc]
      rw [htr, re_trace_posI_mul_conj (hEh a x)]
    have hs2 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
          (Matrix.trace (U t a x * dU b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ)).re) = Sbwd := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Equiv.sum_comp (translation (n := n) b).symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (Matrix.trace (U t b (before b x) * dU a (after b (before b x)) *
        (U t b (after a (before b x)))ᴴ * (U t a (before b x))ᴴ)).re = _
      rw [site_after_before]
      have htr : Matrix.trace (U t b (before b x) * dU a x *
            (U t b (after a (before b x)))ᴴ * (U t a (before b x))ᴴ) =
          Matrix.trace ((-Complex.I) • (E t a x *
            (U t a x * (U t b (after a (before b x)))ᴴ * (U t a (before b x))ᴴ * U t b (before b x)))) := by
        simp only [dU, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (U t b (before b x))]
        simp only [Matrix.mul_assoc]
      rw [htr, re_trace_negI_mul]
    have hsplit :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
          -((Matrix.trace (dU a x * U t b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ)).re +
            (Matrix.trace (U t a x * dU b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ)).re +
            (Matrix.trace (U t a x * U t b (after a x) * (dU a (after b x))ᴴ * (U t b x)ᴴ)).re +
            (Matrix.trace (U t a x * U t b (after a x) * (U t a (after b x))ᴴ * (dU b x)ᴴ)).re)) =
        -((∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
            (Matrix.trace (dU a x * U t b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ)).re) +
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
            (Matrix.trace (U t a x * dU b (after a x) * (U t a (after b x))ᴴ * (U t b x)ᴴ)).re) +
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
            (Matrix.trace (U t a x * U t b (after a x) * (dU a (after b x))ᴴ * (U t b x)ᴴ)).re) +
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
            (Matrix.trace (U t a x * U t b (after a x) * (U t a (after b x))ᴴ * (dU b x)ᴴ)).re)) := by
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [hsplit, hs1, hs2, hs3, hs4, hStot]
    ring
  unfold ymHamiltonian
  refine (hElec.add hMag).congr_deriv ?_
  ring

/-- **Ścisłe zachowanie hamiltonianu Koguta–Susskinda `SU(3)`.** -/
theorem su3YM_energy_conserved
    (U : ℝ → NonAbelianLinks n 3)
    (E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)
    (hDyn : SU3YangMillsDynamics U E) (t : ℝ) :
    ymHamiltonian (U t) (E t) = ymHamiltonian (U 0) (E 0) := by
  have hrate (s : ℝ) : HasDerivAt (fun τ => ymHamiltonian (U τ) (E τ)) 0 s :=
    su3YM_hamiltonian_hasDerivAt_zero
      (fun a x => (hDyn.2.1 s a x).1) (fun a x => (hDyn.2.1 s a x).2)
      (hDyn.2.2.1 s) (hDyn.2.2.2 s)
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) t 0

/-! ### 4. Ścisłe zachowanie nieabelowego prawa Gaussa `ymGauss` -/

/-- **Kluczowa tożsamość nieabelowego prawa Gaussa:**
dla unitarnych łączy `U` dywergencja kowariantna sumy zszywek `ymStapleSum` jest HERMITOWSKA,
więc jej rzut `su3Proj` znika tożsamościowo (rozkład 3-częściowy: `t1 = t1ᴴ`, `t2 + t3 = 0`, `t4 = t4ᴴ`). -/
theorem covDiv_ymForce_eq_zero (U : NonAbelianLinks n 3)
    (hU : ∀ a x, IsUnitaryMat (U a x)) (x : Sites n) :
    (∑ a : Fin 3, (ymForce U a x - (U a (before a x))ᴴ * ymForce U a (before a x) * U a (before a x))) = 0 := by
  have hproj :
      (∑ a : Fin 3, (ymForce U a x - (U a (before a x))ᴴ * ymForce U a (before a x) * U a (before a x))) =
      su3Proj (∑ a : Fin 3,
        (ymStapleSum U a x - (U a (before a x))ᴴ * ymStapleSum U a (before a x) * U a (before a x))) := by
    rw [su3Proj_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold ymForce
    rw [su3Proj_sub, su3Proj_conj_unitary (hU a (before a x))]
  rw [hproj]
  apply su3Proj_of_hermitian
  let t1 (a b : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := plaquette U a b x
  let t2 (a b : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
    U a x * (U b (after a (before b x)))ᴴ * (U a (before b x))ᴴ * U b (before b x)
  let t3 (a b : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
    (U a (before a x))ᴴ * plaquette U a b (before a x) * U a (before a x)
  let t4 (a b : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
    (U a (before a x))ᴴ *
      (U a (before a x) * (U b (after a (before b (before a x))))ᴴ *
        (U a (before b (before a x)))ᴴ * U b (before b (before a x))) *
      U a (before a x)
  have hdecomp :
      (∑ a : Fin 3,
        (ymStapleSum U a x - (U a (before a x))ᴴ * ymStapleSum U a (before a x) * U a (before a x))) =
      (∑ a : Fin 3, ∑ b : Fin 3, t1 a b) +
      ((∑ a : Fin 3, ∑ b : Fin 3, t2 a b) - (∑ a : Fin 3, ∑ b : Fin 3, t3 a b)) -
      (∑ a : Fin 3, ∑ b : Fin 3, t4 a b) := by
    have hS (a : Fin 3) :
        ymStapleSum U a x - (U a (before a x))ᴴ * ymStapleSum U a (before a x) * U a (before a x) =
        ((∑ b : Fin 3, t1 a b) + ∑ b : Fin 3, t2 a b) -
          ((∑ b : Fin 3, t3 a b) + ∑ b : Fin 3, t4 a b) := by
      simp only [ymStapleSum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul,
        Finset.sum_add_distrib, t1, t2, t3, t4, Matrix.mul_assoc]
    simp only [hS, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  have ht1 : (∑ a : Fin 3, ∑ b : Fin 3, t1 a b)ᴴ = ∑ a : Fin 3, ∑ b : Fin 3, t1 a b := by
    rw [Matrix.conjTranspose_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [t1, plaquette, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have ht23 : (∑ a : Fin 3, ∑ b : Fin 3, t2 a b) = ∑ a : Fin 3, ∑ b : Fin 3, t3 a b := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hunit := (hU b (before b x)).1
    simp only [t2, t3, plaquette, ← Matrix.mul_assoc]
    rw [hunit, Matrix.one_mul, site_after_before]
  have ht4 : (∑ a : Fin 3, ∑ b : Fin 3, t4 a b)ᴴ = ∑ a : Fin 3, ∑ b : Fin 3, t4 a b := by
    have hsimp (a b : Fin 3) :
        t4 a b = (U b (before b x))ᴴ * (U a (before b (before a x)))ᴴ *
          U b (before b (before a x)) * U a (before a x) := by
      have hunit := (hU a (before a x)).1
      have hsh : after a (before b (before a x)) = before b x := by
        rw [before_comm a b, site_after_before]
      simp only [t4, hsh, ← Matrix.mul_assoc]
      rw [hunit, Matrix.one_mul]
    rw [Matrix.conjTranspose_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsimp a b, hsimp b a, before_comm b a]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hdecomp, ht23, sub_self, add_zero, Matrix.conjTranspose_sub, ht1, ht4]

/-- **Ścisłe zachowanie nieabelowego prawa Gaussa `ymGauss` wzdłuż `SU3YangMillsDynamics`.** -/
theorem su3YM_gauss_conserved
    (U : ℝ → NonAbelianLinks n 3)
    (E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)
    (hDyn : SU3YangMillsDynamics U E) (t : ℝ) (x : Sites n) :
    ymGauss (U t) (E t) x = ymGauss (U 0) (E 0) x := by
  ext i j
  have hrate (s : ℝ) : HasDerivAt (fun τ => ymGauss (U τ) (E τ) x i j) 0 s := by
    have hterm (a : Fin 3) :
        HasDerivAt
          (fun τ => (E τ a x - (U τ a (before a x))ᴴ * E τ a (before a x) * U τ a (before a x)) i j)
          ((ymForce (U s) a x -
            (U s a (before a x))ᴴ * ymForce (U s) a (before a x) * U s a (before a x)) i j) s := by
      let dU : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I) • (E s a (before a x) * U s a (before a x))
      have hdU : ∀ p q, HasDerivAt (fun τ => U τ a (before a x) p q) (dU p q) s := hDyn.2.2.1 s a (before a x)
      have hdUdag : ∀ p q, HasDerivAt (fun τ => (U τ a (before a x))ᴴ p q) (dUᴴ p q) s :=
        hasDerivAt_mat_conjTranspose hdU
      have h12 := hasDerivAt_mat_mul hdUdag (hDyn.2.2.2 s a (before a x))
      have h123 := hasDerivAt_mat_mul h12 hdU i j
      have hEh : (E s a (before a x))ᴴ = E s a (before a x) := (hDyn.2.1 s a (before a x)).1
      have hdUdag_eq : dUᴴ = Complex.I • ((U s a (before a x))ᴴ * E s a (before a x)) := by
        simp only [dU, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hEh,
          star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      have hcancel :
          (dUᴴ * E s a (before a x) + (U s a (before a x))ᴴ * ymForce (U s) a (before a x)) * U s a (before a x) +
            (U s a (before a x))ᴴ * E s a (before a x) * dU =
          (U s a (before a x))ᴴ * ymForce (U s) a (before a x) * U s a (before a x) := by
        rw [hdUdag_eq]
        simp only [dU, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        rw [add_right_comm, ← add_smul, add_neg_cancel, zero_smul, zero_add]
      simp only [Matrix.sub_apply]
      refine ((hDyn.2.2.2 s a x i j).sub h123).congr_deriv ?_
      rw [hcancel]
    have hfun : (fun τ => ymGauss (U τ) (E τ) x i j) =
        fun τ => ∑ a : Fin 3, (E τ a x - (U τ a (before a x))ᴴ * E τ a (before a x) * U τ a (before a x)) i j := by
      funext τ; unfold ymGauss; simp only [Matrix.sum_apply]
    rw [hfun]
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hterm a).congr_deriv ?_
    have h0 := covDiv_ymForce_eq_zero (U s) (fun a y => (hDyn.1 s a y).1) x
    have hij := congrFun (congrFun h0 i) j
    simpa only [Matrix.sum_apply, Matrix.zero_apply] using hij
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) t 0

/-! ### 5. Lokalna kowariancja cechowania `SU(3)` pełnej dynamiki -/

def su3GaugeTransformE (G : GaugeField n 3)
    (E : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ) :
    Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ :=
  fun a x => G x * E a x * (G x)ᴴ

/-- **Lokalna kowariancja cechowania `SU(3)` pełnej dynamiki Koguta–Susskinda:**
statyczna transformacja `G : Sites n → SU(3)` zachowuje `SU3YangMillsDynamics`,
`ymHamiltonian` i kowariantnie sprzęga `ymGauss`. -/
theorem su3YM_gauge_covariant (G : GaugeField n 3) (hG : ∀ x, IsSU3Mat (G x))
    (U : ℝ → NonAbelianLinks n 3)
    (E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)
    (hDyn : SU3YangMillsDynamics U E) :
    SU3YangMillsDynamics
      (fun t => nonAbelianGaugeTransform G (U t))
      (fun t => su3GaugeTransformE G (E t)) ∧
    (∀ t, ymHamiltonian (nonAbelianGaugeTransform G (U t)) (su3GaugeTransformE G (E t)) =
          ymHamiltonian (U t) (E t)) ∧
    (∀ t x, ymGauss (nonAbelianGaugeTransform G (U t)) (su3GaugeTransformE G (E t)) x =
            G x * ymGauss (U t) (E t) x * (G x)ᴴ) := by
  have hGunit (x : Sites n) : IsUnitaryMat (G x) := (hG x).1
  have hGdet (x : Sites n) : Matrix.det (G x) = 1 := (hG x).2
  have hGdag_unit (x : Sites n) : IsUnitaryMat (G x)ᴴ := by
    exact ⟨by rw [Matrix.conjTranspose_conjTranspose]; exact (hGunit x).2,
           by rw [Matrix.conjTranspose_conjTranspose]; exact (hGunit x).1⟩
  have hGdag_det (x : Sites n) : Matrix.det (G x)ᴴ = 1 := by
    rw [Matrix.det_conjTranspose, hGdet, star_one]
  have hStCov (U₀ : NonAbelianLinks n 3) (a : Fin 3) (x : Sites n) :
      ymStapleSum (nonAbelianGaugeTransform G U₀) a x = G x * ymStapleSum U₀ a x * (G x)ᴴ := by
    unfold ymStapleSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul]
    refine congrArg₂ (· + ·) (plaquette_gauge_covariant G hGunit U₀ a b x) ?_
    · unfold nonAbelianGaugeTransform
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        site_after_before]
      have h1 : (G (after a x))ᴴ * G (after a x) = 1 := (hGunit _).1
      have h2 : (G (before b x))ᴴ * G (before b x) = 1 := (hGunit _).1
      have h3 : (G (after a (before b x)))ᴴ * G (after a (before b x)) = 1 := (hGunit _).1
      have hsh1 : after b (after a (before b x)) = after a x := by
        rw [after_comm b a, site_after_before]
      rw [hsh1]
      calc G x * (U₀ a x * ((G (after a x))ᴴ * (G (after a x) *
              ((U₀ b (after a (before b x)))ᴴ * ((G (after a (before b x)))ᴴ *
                (G (after a (before b x)) * ((U₀ a (before b x))ᴴ *
                  ((G (before b x))ᴴ * (G (before b x) * (U₀ b (before b x) * (G x)ᴴ))))))))))
          = G x * (U₀ a x * (((G (after a x))ᴴ * G (after a x)) *
              ((U₀ b (after a (before b x)))ᴴ * (((G (after a (before b x)))ᴴ *
                G (after a (before b x))) * ((U₀ a (before b x))ᴴ *
                  (((G (before b x))ᴴ * G (before b x)) * (U₀ b (before b x) * (G x)ᴴ))))))) := by
            simp only [Matrix.mul_assoc]
        _ = G x * (U₀ a x * ((U₀ b (after a (before b x)))ᴴ *
              ((U₀ a (before b x))ᴴ * (U₀ b (before b x) * (G x)ᴴ)))) := by
            rw [h1, h2, h3, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul]
  have hForceCov (U₀ : NonAbelianLinks n 3) (a : Fin 3) (x : Sites n) :
      ymForce (nonAbelianGaugeTransform G U₀) a x = G x * ymForce U₀ a x * (G x)ᴴ := by
    unfold ymForce
    rw [hStCov]
    have h := su3Proj_conj_unitary (V := (G x)ᴴ) (M := ymStapleSum U₀ a x) (hGdag_unit x)
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  have hConstMul {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {dA : Matrix (Fin 3) (Fin 3) ℂ} {t : ℝ}
      (L R : Matrix (Fin 3) (Fin 3) ℂ)
      (hA : ∀ i j, HasDerivAt (fun s => A s i j) (dA i j) t) (i j : Fin 3) :
      HasDerivAt (fun s => (L * A s * R) i j) ((L * dA * R) i j) t := by
    have h1 := hasDerivAt_mat_mul (A := fun _ => L) (dA := 0) (fun p q => hasDerivAt_const t _) hA
    have h2 := hasDerivAt_mat_mul h1 (B := fun _ => R) (dB := 0) (fun p q => hasDerivAt_const t _) i j
    refine h2.congr_deriv ?_
    simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t a x
    refine ⟨?_, ?_⟩
    · unfold nonAbelianGaugeTransform
      exact isUnitaryMat_mul (isUnitaryMat_mul (hGunit x) (hDyn.1 t a x).1) (hGdag_unit (after a x))
    · unfold nonAbelianGaugeTransform
      rw [Matrix.det_mul, Matrix.det_mul, hGdet x, (hDyn.1 t a x).2, hGdag_det (after a x)]
      ring
  · intro t a x
    unfold su3GaugeTransformE
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (hDyn.2.1 t a x).1]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hGunit x).1, Matrix.one_mul, (hDyn.2.1 t a x).2]
  · intro t a x i j
    unfold nonAbelianGaugeTransform su3GaugeTransformE
    refine (hConstMul (G x) (G (after a x))ᴴ (hDyn.2.2.1 t a x) i j).congr_deriv ?_
    have hmul :
        G x * ((-Complex.I) • (E t a x * U t a x)) * (G (after a x))ᴴ =
        (-Complex.I) • ((G x * E t a x * (G x)ᴴ) * (G x * U t a x * (G (after a x))ᴴ)) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      refine congrArg ((-Complex.I) • ·) ?_
      calc G x * (E t a x * (U t a x * (G (after a x))ᴴ))
          = G x * (E t a x * (((G x)ᴴ * G x) * (U t a x * (G (after a x))ᴴ))) := by
            rw [(hGunit x).1, Matrix.one_mul]
        _ = G x * (E t a x * ((G x)ᴴ * (G x * (U t a x * (G (after a x))ᴴ)))) := by
            simp only [Matrix.mul_assoc]
    exact congrFun (congrFun hmul i) j
  · intro t a x i j
    unfold su3GaugeTransformE
    rw [hForceCov]
    exact hConstMul (G x) (G x)ᴴ (hDyn.2.2.2 t a x) i j
  · intro t
    unfold ymHamiltonian su3GaugeTransformE
    refine congrArg₂ (· + ·) (congrArg (· / 2) ?_) (congrArg (· / 2) ?_)
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      have htr : Matrix.trace ((G x * E t a x * (G x)ᴴ) * (G x * E t a x * (G x)ᴴ)) =
          Matrix.trace (E t a x * E t a x) := by
        calc Matrix.trace ((G x * E t a x * (G x)ᴴ) * (G x * E t a x * (G x)ᴴ))
            = Matrix.trace (G x * E t a x * ((G x)ᴴ * G x) * E t a x * (G x)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.trace (G x * (E t a x * E t a x) * (G x)ᴴ) := by
              rw [(hGunit x).1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((G x)ᴴ * G x * (E t a x * E t a x)) := by
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          _ = Matrix.trace (E t a x * E t a x) := by
              rw [(hGunit x).1, Matrix.one_mul]
      rw [htr]
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun x _ =>
          wilsonPlaquetteAction_gauge_invariant G hGunit (U t) a b x
  · intro t x
    unfold ymGauss nonAbelianGaugeTransform su3GaugeTransformE
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sub, Matrix.sub_mul]
    refine congrArg (HSub.hSub (G x * E t a x * (G x)ᴴ)) ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, site_after_before,
      Matrix.mul_assoc]
    have h1 : (G (before a x))ᴴ * G (before a x) = 1 := (hGunit _).1
    calc G x * ((U t a (before a x))ᴴ * ((G (before a x))ᴴ * (G (before a x) *
            (E t a (before a x) * ((G (before a x))ᴴ * (G (before a x) *
              (U t a (before a x) * (G x)ᴴ)))))))
        = G x * ((U t a (before a x))ᴴ * (((G (before a x))ᴴ * G (before a x)) *
            (E t a (before a x) * (((G (before a x))ᴴ * G (before a x)) *
              (U t a (before a x) * (G x)ᴴ))))) := by simp only [Matrix.mul_assoc]
      _ = G x * ((U t a (before a x))ᴴ * (E t a (before a x) * (U t a (before a x) * (G x)ᴴ))) := by
          rw [h1, Matrix.one_mul, Matrix.one_mul]

/-! ### 6. Globalne istnienie i jednoznaczność (`∃!`) na całym `ℝ` -/

abbrev RawLinks (n : Fin 3 → ℕ) : Type := Fin 3 → Sites n → Fin 3 → Fin 3 → ℂ
abbrev RawYMState (n : Fin 3 → ℕ) : Type := RawLinks n × RawLinks n

def toLinks (R : RawLinks n) : NonAbelianLinks n 3 := fun a x => Matrix.of (R a x)
def ofLinks (U : NonAbelianLinks n 3) : RawLinks n := fun a x i j => U a x i j

def ymSpeed (s : RawYMState n) : RawYMState n :=
  (fun a x i j => (-Complex.I) * (toLinks s.2 a x * toLinks s.1 a x) i j,
   fun a x i j => ymForce (toLinks s.1) a x i j)

omit [∀ a, NeZero (n a)] in
private theorem hasDerivAt_rawYM_iff (u : ℝ → RawYMState n) (w : RawYMState n) (t : ℝ) :
    HasDerivAt u w t ↔
      ((∀ a x i j, HasDerivAt (fun s => (u s).1 a x i j) (w.1 a x i j) t) ∧
       (∀ a x i j, HasDerivAt (fun s => (u s).2 a x i j) (w.2 a x i j) t)) := by
  constructor
  · intro h
    have h1 := (ContinuousLinearMap.fst ℝ (RawLinks n) (RawLinks n)).hasFDerivAt.comp_hasDerivAt t h
    have h2 := (ContinuousLinearMap.snd ℝ (RawLinks n) (RawLinks n)).hasFDerivAt.comp_hasDerivAt t h
    exact ⟨fun a x i j =>
             hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp h1 a) x) i) j,
           fun a x i j =>
             hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp h2 a) x) i) j⟩
  · rintro ⟨h1, h2⟩
    have d1 : HasDerivAt (fun s => (u s).1) w.1 t :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h1 a x i j
    have d2 : HasDerivAt (fun s => (u s).2) w.2 t :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
        hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => h2 a x i j
    exact d1.prodMk d2

private theorem ymSpeed_contDiff : ContDiff ℝ 1 (ymSpeed (n := n)) := by
  have hUcoord (a : Fin 3) (x : Sites n) (i j : Fin 3) :
      ContDiff ℝ 1 (fun s : RawYMState n => s.1 a x i j) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_fst a) x) i) j
  have hEcoord (a : Fin 3) (x : Sites n) (i j : Fin 3) :
      ContDiff ℝ 1 (fun s : RawYMState n => s.2 a x i j) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_snd a) x) i) j
  have hUdag (a : Fin 3) (x : Sites n) (i j : Fin 3) :
      ContDiff ℝ 1 (fun s : RawYMState n => star (s.1 a x j i)) :=
    Complex.conjCLE.contDiff.comp (hUcoord a x j i)
  have hMatMul {F G : RawYMState n → Matrix (Fin 3) (Fin 3) ℂ}
      (hF : ∀ i j, ContDiff ℝ 1 (fun s => F s i j))
      (hG : ∀ i j, ContDiff ℝ 1 (fun s => G s i j)) (i j : Fin 3) :
      ContDiff ℝ 1 (fun s => (F s * G s) i j) := by
    have hfun : (fun s => (F s * G s) i j) = fun s => ∑ k : Fin 3, F s i k * G s k j := by
      funext s; rfl
    rw [hfun]
    exact ContDiff.sum fun k _ => (hF i k).mul (hG k j)
  have hPart1 : ContDiff ℝ 1 (fun s : RawYMState n => (ymSpeed s).1) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x =>
      contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    exact contDiff_const.mul (hMatMul (hEcoord a x) (hUcoord a x) i j)
  have hPart2 : ContDiff ℝ 1 (fun s : RawYMState n => (ymSpeed s).2) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
    have hSt (i j : Fin 3) : ContDiff ℝ 1 (fun s : RawYMState n => ymStapleSum (toLinks s.1) a x i j) := by
      have hfun : (fun s : RawYMState n => ymStapleSum (toLinks s.1) a x i j) =
          fun s => ∑ b : Fin 3,
            (plaquette (toLinks s.1) a b x i j +
              (toLinks s.1 a x * (toLinks s.1 b (after a (before b x)))ᴴ *
                (toLinks s.1 a (before b x))ᴴ * toLinks s.1 b (before b x)) i j) := by
        funext s; unfold ymStapleSum; simp only [Matrix.sum_apply, Matrix.add_apply]
      rw [hfun]
      refine ContDiff.sum fun b _ => ContDiff.add ?_ ?_
      · exact hMatMul
          (hMatMul (hMatMul (hUcoord a x) (hUcoord b (after a x))) (hUdag a (after b x)))
          (hUdag b x) i j
      · exact hMatMul
          (hMatMul (hMatMul (hUcoord a x) (hUdag b (after a (before b x)))) (hUdag a (before b x)))
          (hUcoord b (before b x)) i j
    have hH (i j : Fin 3) :
        ContDiff ℝ 1 (fun s : RawYMState n =>
          ((-Complex.I / 2) • (ymStapleSum (toLinks s.1) a x - (ymStapleSum (toLinks s.1) a x)ᴴ)) i j) := by
      have hfun :
          (fun s : RawYMState n =>
            ((-Complex.I / 2) • (ymStapleSum (toLinks s.1) a x - (ymStapleSum (toLinks s.1) a x)ᴴ)) i j) =
          fun s => (-Complex.I / 2) *
            (ymStapleSum (toLinks s.1) a x i j - star (ymStapleSum (toLinks s.1) a x j i)) := by
        funext s; simp [Matrix.conjTranspose_apply]
      rw [hfun]
      exact contDiff_const.mul ((hSt i j).sub (Complex.conjCLE.contDiff.comp (hSt j i)))
    have hTrH :
        ContDiff ℝ 1 (fun s : RawYMState n =>
          Matrix.trace ((-Complex.I / 2) • (ymStapleSum (toLinks s.1) a x - (ymStapleSum (toLinks s.1) a x)ᴴ))) :=
      ContDiff.sum fun k _ => hH k k
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have hfun : (fun s : RawYMState n => (ymSpeed s).2 a x i j) =
        fun s =>
          ((-Complex.I / 2) • (ymStapleSum (toLinks s.1) a x - (ymStapleSum (toLinks s.1) a x)ᴴ)) i j -
          (Matrix.trace ((-Complex.I / 2) • (ymStapleSum (toLinks s.1) a x - (ymStapleSum (toLinks s.1) a x)ᴴ)) / 3) *
            (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
      funext s; simp [ymSpeed, ymForce, su3Proj]
    rw [hfun]
    exact (hH i j).sub ((hTrH.div_const (3 : ℂ)).mul contDiff_const)
  exact hPart1.prodMk hPart2

omit [∀ a, NeZero (n a)] in
private theorem unitary_entry_norm_le_one {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : IsUnitaryMat M) (i j : Fin 3) : ‖M i j‖ ≤ 1 := by
  have hjj : (Mᴴ * M) j j = 1 := by rw [hM.1]; simp
  have hsum : (∑ k : Fin 3, ‖M k j‖ ^ 2) = 1 := by
    have hre := congrArg Complex.re hjj
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
    have hpt (k : Fin 3) : (star (M k j) * M k j).re = ‖M k j‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.normSq_apply]
      ring
    simpa only [hpt] using hre
  have hle : ‖M i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖M k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (M i j)]

omit [∀ a, NeZero (n a)] in
private theorem hermitian_trace_sq_re {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Mᴴ = M) :
    (Matrix.trace (M * M)).re = ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : M j i = star (M i j) := by
    have := congrFun (congrFun hM j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hji, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
  ring

private theorem rawYM_norm_le_of_invariants {s : RawYMState n}
    (hU : ∀ a x, IsUnitaryMat (toLinks s.1 a x))
    (hEh : ∀ a x, (toLinks s.2 a x)ᴴ = toLinks s.2 a x) :
    ‖s‖ ≤ max 1 (Real.sqrt (2 * ymHamiltonian (toLinks s.1) (toLinks s.2))) := by
  have hBnn : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, wilsonPlaquetteAction (toLinks s.1) a b x :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      wilsonActionMat_nonneg (plaquette_unitary hU a b x)
  have hEsum_le :
      (∑ a : Fin 3, ∑ x : Sites n, ∑ i : Fin 3, ∑ j : Fin 3, ‖s.2 a x i j‖ ^ 2) ≤
        2 * ymHamiltonian (toLinks s.1) (toLinks s.2) := by
    unfold ymHamiltonian
    have heq : (∑ a : Fin 3, ∑ x : Sites n, (Matrix.trace (toLinks s.2 a x * toLinks s.2 a x)).re) =
        ∑ a : Fin 3, ∑ x : Sites n, ∑ i : Fin 3, ∑ j : Fin 3, ‖s.2 a x i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
      exact hermitian_trace_sq_re (hEh a x)
    rw [heq]
    linarith
  have h1 : ‖s.1‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a; rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro x; rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    exact unitary_entry_norm_le_one (hU a x) i j
  have h2 : ‖s.2‖ ≤ Real.sqrt (2 * ymHamiltonian (toLinks s.1) (toLinks s.2)) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro a; rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro x; rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i; rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    have hsq : ‖s.2 a x i j‖ ^ 2 ≤ 2 * ymHamiltonian (toLinks s.1) (toLinks s.2) := by
      have h1' : ‖s.2 a x i j‖ ^ 2 ≤ ∑ j' : Fin 3, ‖s.2 a x i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖s.2 a x i j'‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
      have h2' : (∑ j' : Fin 3, ‖s.2 a x i j'‖ ^ 2) ≤
          ∑ i' : Fin 3, ∑ j' : Fin 3, ‖s.2 a x i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin 3, ‖s.2 a x i' j'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h3' : (∑ i' : Fin 3, ∑ j' : Fin 3, ‖s.2 a x i' j'‖ ^ 2) ≤
          ∑ x' : Sites n, ∑ i' : Fin 3, ∑ j' : Fin 3, ‖s.2 a x' i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun x' => ∑ i' : Fin 3, ∑ j' : Fin 3, ‖s.2 a x' i' j'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ x)
      have h4' : (∑ x' : Sites n, ∑ i' : Fin 3, ∑ j' : Fin 3, ‖s.2 a x' i' j'‖ ^ 2) ≤
          ∑ a' : Fin 3, ∑ x' : Sites n, ∑ i' : Fin 3, ∑ j' : Fin 3, ‖s.2 a' x' i' j'‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun a' => ∑ x' : Sites n, ∑ i' : Fin 3, ∑ j' : Fin 3, ‖s.2 a' x' i' j'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      linarith
    calc ‖s.2 a x i j‖ = Real.sqrt (‖s.2 a x i j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * ymHamiltonian (toLinks s.1) (toLinks s.2)) := Real.sqrt_le_sqrt hsq
  rw [Prod.norm_def]
  exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))

/-- **Globalne istnienie i jednoznaczność (`∃!`) nieabelowej dynamiki `SU(3)` na całym `ℝ`:**
dla DOWOLNYCH danych początkowych `(U₀, E₀)` spełniających `IsSU3Mat` oraz `E₀ᴴ = E₀, trace E₀ = 0`
istnieje dokładnie jedno globalne rozwiązanie `SU3YangMillsDynamics` na całym `ℝ`. -/
theorem su3YM_global_well_posed
    (U₀ : NonAbelianLinks n 3)
    (E₀ : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ)
    (hU₀ : ∀ a x, IsSU3Mat (U₀ a x))
    (hE₀ : ∀ a x, (E₀ a x)ᴴ = E₀ a x ∧ Matrix.trace (E₀ a x) = 0) :
    ∃! sol : ℝ → NonAbelianLinks n 3 × (Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ),
      sol 0 = (U₀, E₀) ∧
      SU3YangMillsDynamics (fun t => (sol t).1) (fun t => (sol t).2) := by
  let x₀ : RawYMState n := (ofLinks U₀, ofLinks E₀)
  let H₀ : ℝ := ymHamiltonian U₀ E₀
  let Rbound : ℝ := max 1 (Real.sqrt (2 * H₀)) + 1
  -- 0. Zachowanie niezmienników (Eᴴ = E, tr E = 0, U ∈ SU(3), H = H₀) na przedziale [lo, hi] ∋ 0
  have hInvOn (u : ℝ → RawYMState n) (hu0 : u 0 = x₀) (lo hi : ℝ)
      (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
      (hDer : ∀ s ∈ Icc lo hi, HasDerivAt u (ymSpeed (u s)) s) :
      (∀ s ∈ Icc lo hi, ∀ a x,
        (toLinks (u s).2 a x)ᴴ = toLinks (u s).2 a x ∧ Matrix.trace (toLinks (u s).2 a x) = 0) ∧
      (∀ s ∈ Icc lo hi, ∀ a x, IsSU3Mat (toLinks (u s).1 a x)) ∧
      (∀ s ∈ Icc lo hi, ymHamiltonian (toLinks (u s).1) (toLinks (u s).2) = H₀) := by
    have hEinv : ∀ s ∈ Icc lo hi, ∀ a x,
        (toLinks (u s).2 a x)ᴴ = toLinks (u s).2 a x ∧ Matrix.trace (toLinks (u s).2 a x) = 0 := by
      intro s hs a x
      have hH : (toLinks (u s).2 a x)ᴴ = toLinks (u s).2 a x := by
        ext i j
        have hrate (τ : ℝ) (hτ : τ ∈ Icc lo hi) :
            HasDerivAt (fun r => (toLinks (u r).2 a x)ᴴ i j - toLinks (u r).2 a x i j) 0 τ := by
          have hE := ((hasDerivAt_rawYM_iff u (ymSpeed (u τ)) τ).mp (hDer τ hτ)).2 a x
          refine ((hasDerivAt_mat_conjTranspose hE i j).sub (hE i j)).congr_deriv ?_
          have hh := ymForce_hermitian (toLinks (u τ).1) a x
          have hij := congrFun (congrFun hh i) j
          simp only [Matrix.conjTranspose_apply] at hij
          change star (ymForce (toLinks (u τ).1) a x j i) - ymForce (toLinks (u τ).1) a x i j = 0
          rw [hij, sub_self]
        have hconst := constant_of_has_deriv_right_zero
          (f := fun r => (toLinks (u r).2 a x)ᴴ i j - toLinks (u r).2 a x i j)
          (fun τ hτ => (hrate τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ => (hrate τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
        have hEq := (hconst s hs).trans (hconst 0 ⟨hlo, hhi⟩).symm
        have h0 : (toLinks (u 0).2 a x)ᴴ i j - toLinks (u 0).2 a x i j = 0 := by
          rw [hu0]; change (E₀ a x)ᴴ i j - E₀ a x i j = 0; rw [(hE₀ a x).1, sub_self]
        exact sub_eq_zero.mp (hEq.trans h0)
      have hTr : Matrix.trace (toLinks (u s).2 a x) = 0 := by
        have hrate (τ : ℝ) (hτ : τ ∈ Icc lo hi) :
            HasDerivAt (fun r => Matrix.trace (toLinks (u r).2 a x)) 0 τ := by
          have hE := ((hasDerivAt_rawYM_iff u (ymSpeed (u τ)) τ).mp (hDer τ hτ)).2 a x
          refine (hasDerivAt_mat_trace hE).congr_deriv ?_
          exact ymForce_traceless (toLinks (u τ).1) a x
        have hconst := constant_of_has_deriv_right_zero
          (f := fun r => Matrix.trace (toLinks (u r).2 a x))
          (fun τ hτ => (hrate τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ => (hrate τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
        have hEq := (hconst s hs).trans (hconst 0 ⟨hlo, hhi⟩).symm
        have h0 : Matrix.trace (toLinks (u 0).2 a x) = 0 := by
          rw [hu0]; exact (hE₀ a x).2
        exact hEq.trans h0
      exact ⟨hH, hTr⟩
    have hUinv : ∀ s ∈ Icc lo hi, ∀ a x, IsSU3Mat (toLinks (u s).1 a x) := by
      intro s hs a x
      have hUdagU : (toLinks (u s).1 a x)ᴴ * toLinks (u s).1 a x = 1 := by
        ext i j
        have hrate (τ : ℝ) (hτ : τ ∈ Icc lo hi) :
            HasDerivAt (fun r => ((toLinks (u r).1 a x)ᴴ * toLinks (u r).1 a x) i j) 0 τ := by
          have hU := ((hasDerivAt_rawYM_iff u (ymSpeed (u τ)) τ).mp (hDer τ hτ)).1 a x
          let dU : Matrix (Fin 3) (Fin 3) ℂ :=
            (-Complex.I) • (toLinks (u τ).2 a x * toLinks (u τ).1 a x)
          have hdU : ∀ p q, HasDerivAt (fun r => toLinks (u r).1 a x p q) (dU p q) τ := hU
          have hdUdag := hasDerivAt_mat_conjTranspose hdU
          refine (hasDerivAt_mat_mul hdUdag hdU i j).congr_deriv ?_
          have hEh := (hEinv τ hτ a x).1
          have hzero : dUᴴ * toLinks (u τ).1 a x + (toLinks (u τ).1 a x)ᴴ * dU = 0 := by
            simp only [dU, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hEh,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
            rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← add_smul, add_neg_cancel,
              zero_smul]
          rw [hzero]; rfl
        have hconst := constant_of_has_deriv_right_zero
          (f := fun r => ((toLinks (u r).1 a x)ᴴ * toLinks (u r).1 a x) i j)
          (fun τ hτ => (hrate τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ => (hrate τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
        have hEq := (hconst s hs).trans (hconst 0 ⟨hlo, hhi⟩).symm
        have h0 : ((toLinks (u 0).1 a x)ᴴ * toLinks (u 0).1 a x) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
          rw [hu0]; change ((U₀ a x)ᴴ * U₀ a x) i j = _; rw [(hU₀ a x).1.1]
        exact hEq.trans h0
      have hUnit : IsUnitaryMat (toLinks (u s).1 a x) :=
        ⟨hUdagU, mul_eq_one_comm.mp hUdagU⟩
      have hDet : Matrix.det (toLinks (u s).1 a x) = 1 := by
        have hrate (τ : ℝ) (hτ : τ ∈ Icc lo hi) :
            HasDerivAt (fun r => Matrix.det (toLinks (u r).1 a x)) 0 τ := by
          have hU := ((hasDerivAt_rawYM_iff u (ymSpeed (u τ)) τ).mp (hDer τ hτ)).1 a x
          let A : Matrix (Fin 3) (Fin 3) ℂ := (-Complex.I) • toLinks (u τ).2 a x
          have hUA : ∀ p q, HasDerivAt (fun r => toLinks (u r).1 a x p q)
              ((A * toLinks (u τ).1 a x) p q) τ := fun p q => by
            have h : HasDerivAt (fun r => toLinks (u r).1 a x p q)
                (((-Complex.I) • (toLinks (u τ).2 a x * toLinks (u τ).1 a x)) p q) τ := hU p q
            simpa only [A, Matrix.smul_mul] using h
          refine (det_fin3_deriv_eq_trace_mul_det hUA).congr_deriv ?_
          have htrA : Matrix.trace A = 0 := by
            simp only [A, Matrix.trace_smul, (hEinv τ hτ a x).2, smul_zero]
          rw [htrA, zero_mul]
        have hconst := constant_of_has_deriv_right_zero
          (f := fun r => Matrix.det (toLinks (u r).1 a x))
          (fun τ hτ => (hrate τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ => (hrate τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
        have hEq := (hconst s hs).trans (hconst 0 ⟨hlo, hhi⟩).symm
        have h0 : Matrix.det (toLinks (u 0).1 a x) = 1 := by
          rw [hu0]; exact (hU₀ a x).2
        exact hEq.trans h0
      exact ⟨hUnit, hDet⟩
    have hHinv : ∀ s ∈ Icc lo hi, ymHamiltonian (toLinks (u s).1) (toLinks (u s).2) = H₀ := by
      have hrate (τ : ℝ) (hτ : τ ∈ Icc lo hi) :
          HasDerivAt (fun r => ymHamiltonian (toLinks (u r).1) (toLinks (u r).2)) 0 τ := by
        have hD := (hasDerivAt_rawYM_iff u (ymSpeed (u τ)) τ).mp (hDer τ hτ)
        exact su3YM_hamiltonian_hasDerivAt_zero
          (fun a x => (hEinv τ hτ a x).1) (fun a x => (hEinv τ hτ a x).2) hD.1 hD.2
      have hconst := constant_of_has_deriv_right_zero
        (f := fun r => ymHamiltonian (toLinks (u r).1) (toLinks (u r).2))
        (fun τ hτ => (hrate τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hrate τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      intro s hs
      have hEq := (hconst s hs).trans (hconst 0 ⟨hlo, hhi⟩).symm
      have h0 : ymHamiltonian (toLinks (u 0).1) (toLinks (u 0).2) = H₀ := by rw [hu0]; rfl
      exact hEq.trans h0
    exact ⟨hEinv, hUinv, hHinv⟩
  -- 1. Jednoznaczność na [-T, T]
  have hUniqueIcc (T : ℝ) (hT : 0 < T) (u v : ℝ → RawYMState n)
      (hu0 : u 0 = x₀) (hv0 : v 0 = x₀)
      (hu : ∀ t ∈ Icc (-T) T, HasDerivAt u (ymSpeed (u t)) t)
      (hv : ∀ t ∈ Icc (-T) T, HasDerivAt v (ymSpeed (v t)) t) :
      ∀ t ∈ Icc (-T) T, u t = v t := by
    have hcontU : ContinuousOn u (Icc (-T) T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hcontV : ContinuousOn v (Icc (-T) T) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
    have hcomp : IsCompact (u '' Icc (-T) T ∪ v '' Icc (-T) T) :=
      (isCompact_Icc.image_of_continuousOn hcontU).union (isCompact_Icc.image_of_continuousOn hcontV)
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : RawYMState n)
    obtain ⟨K, hK⟩ := (ymSpeed_contDiff (n := n)).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_closedBall (0 : RawYMState n) R) (isCompact_closedBall (0 : RawYMState n) R)
    intro t ht
    exact ODE_solution_unique_of_mem_Icc (v := fun _ y => ymSpeed y)
      (s := fun _ => Metric.closedBall (0 : RawYMState n) R) (t₀ := 0)
      (fun _ _ => hK) ⟨by linarith, hT⟩ hcontU
      (fun s hs => hu s (Ioo_subset_Icc_self hs))
      (fun s hs => hR (Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
      hcontV (fun s hs => hv s (Ioo_subset_Icc_self hs))
      (fun s hs => hR (Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
      (hu0.trans hv0.symm) ht
  -- 2. Istnienie na [-T, T] z niezależnym od czasu ograniczeniem Rbound
  have hExistsIcc (T : ℝ) (hT : 0 < T) :
      ∃ u : ℝ → RawYMState n, u 0 = x₀ ∧ ∀ t ∈ Icc (-T) T, HasDerivAt u (ymSpeed (u t)) t := by
    have hRpos : 0 < Rbound := by
      have : (1 : ℝ) ≤ max 1 (Real.sqrt (2 * H₀)) := le_max_left _ _
      linarith
    let χ : ContDiffBump (0 : RawYMState n) := ⟨Rbound, Rbound + 1, hRpos, by linarith⟩
    let vR : RawYMState n → RawYMState n := fun y => ContDiffBump.toFun χ y • ymSpeed y
    have hvR_contDiff : ContDiff ℝ 1 vR := χ.contDiff.smul (ymSpeed_contDiff (n := n))
    have hvR_supp : HasCompactSupport vR := χ.hasCompactSupport.smul_right (f' := ymSpeed)
    obtain ⟨C, hC⟩ := hvR_contDiff.continuous.bounded_above_of_compact_support hvR_supp
    let M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
    have hM : ∀ y, ‖vR y‖ ≤ (M : ℝ) := fun y => (hC y).trans (le_max_left _ _)
    let Tp : ℝ≥0 := ⟨T + 1, by linarith⟩
    let aR : ℝ≥0 := M * Tp
    obtain ⟨K, hK⟩ := hvR_contDiff.contDiffOn.exists_lipschitzOnWith
      (s := Metric.closedBall x₀ (aR : ℝ)) one_ne_zero (convex_closedBall _ _)
      (isCompact_closedBall _ _)
    have hPL : IsPicardLindelof (fun _ : ℝ => vR) (tmin := -(T + 1)) (tmax := T + 1)
        ⟨0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩ x₀ aR 0 M K :=
      IsPicardLindelof.of_time_independent (fun y _ => hM y) hK (by
        have h1 : ((aR : ℝ≥0) : ℝ) = (M : ℝ) * (T + 1) := NNReal.coe_mul M Tp
        rw [h1]; simp)
    obtain ⟨u, hu0, huDeriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hu0' : u 0 = x₀ := hu0
    have huOpen (t : ℝ) (ht : t ∈ Icc (-T) T) : HasDerivAt u (vR (u t)) t := by
      have hmem : Icc (-(T + 1)) (T + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      exact (huDeriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt hmem
    have hTrue (t : ℝ) (ht : t ∈ Icc (-T) T) (hy : ‖u t‖ ≤ Rbound) :
        HasDerivAt u (ymSpeed (u t)) t := by
      have h := huOpen t ht
      have hχ1 : ContDiffBump.toFun χ (u t) = 1 :=
        χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hy)
      have h1 : vR (u t) = ymSpeed (u t) := by
        show ContDiffBump.toFun χ (u t) • ymSpeed (u t) = ymSpeed (u t)
        rw [hχ1, one_smul]
      rwa [h1] at h
    have hcontN : ContinuousOn (fun t => ‖u t‖) (Icc (-T) T) :=
      fun t ht => (huOpen t ht).continuousAt.norm.continuousWithinAt
    have hR0 : ‖u 0‖ ≤ Rbound - 1 := by
      rw [hu0']
      have hb := rawYM_norm_le_of_invariants (s := x₀) (fun a x => (hU₀ a x).1) (fun a x => (hE₀ a x).1)
      have hH0 : ymHamiltonian (toLinks x₀.1) (toLinks x₀.2) = H₀ := rfl
      rw [hH0] at hb
      show ‖x₀‖ ≤ max 1 (Real.sqrt (2 * H₀)) + 1 - 1
      linarith
    have hStayPos : ∀ t ∈ Icc 0 T, ‖u t‖ < Rbound := by
      by_contra hnot; push Not at hnot
      let S : Set ℝ := Icc 0 T ∩ (fun t => ‖u t‖) ⁻¹' Ici Rbound
      have hSne : S.Nonempty := by obtain ⟨t1, ht1, ht1R⟩ := hnot; exact ⟨t1, ht1, ht1R⟩
      have hSbd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
      have hSclosed : IsClosed S :=
        (hcontN.mono (Icc_subset_Icc (by linarith) le_rfl)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let τ := sInf S
      have hτS : τ ∈ S := hSclosed.csInf_mem hSne hSbd
      have hτ0 : 0 ≤ τ := hτS.1.1
      have hτT : τ ≤ T := hτS.1.2
      have hbelow : ∀ s ∈ Icc 0 τ, ‖u s‖ ≤ Rbound := by
        have hlt : ∀ s ∈ Ico 0 τ, ‖u s‖ ≤ Rbound := by
          intro s hs; by_contra hgt; push Not at hgt
          have : τ ≤ s := csInf_le hSbd ⟨⟨hs.1, hs.2.le.trans hτT⟩, hgt.le⟩
          linarith [hs.2]
        intro s hs
        rcases hs.2.lt_or_eq with hsτ | hsτ
        · exact hlt s ⟨hs.1, hsτ⟩
        · rw [hsτ]
          rcases eq_or_lt_of_le hτ0 with h0 | h0
          · rw [← h0]; linarith [hR0]
          · have hcl : τ ∈ closure (Ico 0 τ) := by rw [closure_Ico h0.ne]; exact ⟨hτ0, le_rfl⟩
            exact ContinuousWithinAt.closure_le hcl
              ((hcontN τ ⟨by linarith, hτT⟩).mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
              continuousWithinAt_const hlt
      obtain ⟨hEinv, hUinv, hHinv⟩ := hInvOn u hu0' 0 τ le_rfl hτ0
        (fun s hs => hTrue s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbelow s hs))
      have hτb := rawYM_norm_le_of_invariants (s := u τ)
        (fun a x => (hUinv τ ⟨hτ0, le_rfl⟩ a x).1) (fun a x => (hEinv τ ⟨hτ0, le_rfl⟩ a x).1)
      rw [hHinv τ ⟨hτ0, le_rfl⟩] at hτb
      have hτR : Rbound ≤ ‖u τ‖ := hτS.2
      dsimp only [Rbound] at hτR
      linarith
    have hStayNeg : ∀ t ∈ Icc (-T) 0, ‖u t‖ < Rbound := by
      by_contra hnot; push Not at hnot
      let S : Set ℝ := Icc (-T) 0 ∩ (fun t => ‖u t‖) ⁻¹' Ici Rbound
      have hSne : S.Nonempty := by obtain ⟨t1, ht1, ht1R⟩ := hnot; exact ⟨t1, ht1, ht1R⟩
      have hSbd : BddAbove S := ⟨0, fun _ ht => ht.1.2⟩
      have hSclosed : IsClosed S :=
        (hcontN.mono (Icc_subset_Icc le_rfl (by linarith))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let σ := sSup S
      have hσS : σ ∈ S := hSclosed.csSup_mem hSne hSbd
      have hσ0 : σ ≤ 0 := hσS.1.2
      have hσT : -T ≤ σ := hσS.1.1
      have hbelow : ∀ s ∈ Icc σ 0, ‖u s‖ ≤ Rbound := by
        have hlt : ∀ s ∈ Ioc σ 0, ‖u s‖ ≤ Rbound := by
          intro s hs; by_contra hgt; push Not at hgt
          have : s ≤ σ := le_csSup hSbd ⟨⟨hσT.trans hs.1.le, hs.2⟩, hgt.le⟩
          linarith [hs.1]
        intro s hs
        rcases hs.1.lt_or_eq with hsσ | hsσ
        · exact hlt s ⟨hsσ, hs.2⟩
        · rw [← hsσ]
          rcases eq_or_lt_of_le hσ0 with h0 | h0
          · rw [h0]; linarith [hR0]
          · have hcl : σ ∈ closure (Ioc σ 0) := by rw [closure_Ioc h0.ne]; exact ⟨le_rfl, hσ0⟩
            exact ContinuousWithinAt.closure_le hcl
              ((hcontN σ ⟨hσT, by linarith⟩).mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
              continuousWithinAt_const hlt
      obtain ⟨hEinv, hUinv, hHinv⟩ := hInvOn u hu0' σ 0 hσ0 le_rfl
        (fun s hs => hTrue s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbelow s hs))
      have hσb := rawYM_norm_le_of_invariants (s := u σ)
        (fun a x => (hUinv σ ⟨le_rfl, hσ0⟩ a x).1) (fun a x => (hEinv σ ⟨le_rfl, hσ0⟩ a x).1)
      rw [hHinv σ ⟨le_rfl, hσ0⟩] at hσb
      have hσR : Rbound ≤ ‖u σ‖ := hσS.2
      dsimp only [Rbound] at hσR
      linarith
    refine ⟨u, hu0', fun t ht => hTrue t ht ?_⟩
    rcases le_total 0 t with h0 | h0
    · exact (hStayPos t ⟨h0, ht.2⟩).le
    · exact (hStayNeg t ⟨ht.1, h0⟩).le
  -- 3. Sklejenie na całym ℝ
  choose loc hloc0 hlocDeriv using fun (k : ℕ) => hExistsIcc ((k : ℝ) + 1) (by positivity)
  have hAgree (k l : ℕ) (t : ℝ) (htk : |t| ≤ (k : ℝ) + 1) (htl : |t| ≤ (l : ℝ) + 1) :
      loc k t = loc l t := by
    let T := min ((k : ℝ) + 1) ((l : ℝ) + 1)
    exact hUniqueIcc T (lt_min (by positivity) (by positivity)) (loc k) (loc l) (hloc0 k) (hloc0 l)
      (fun s hs => hlocDeriv k s ⟨(neg_le_neg (min_le_left _ _)).trans hs.1,
        hs.2.trans (min_le_left _ _)⟩)
      (fun s hs => hlocDeriv l s ⟨(neg_le_neg (min_le_right _ _)).trans hs.1,
        hs.2.trans (min_le_right _ _)⟩)
      t (abs_le.mp (le_min htk htl))
  let rawSol : ℝ → RawYMState n := fun t => loc (Nat.ceil |t|) t
  have hsolEq (k : ℕ) (t : ℝ) (ht : |t| ≤ (k : ℝ) + 1) : rawSol t = loc k t :=
    hAgree (Nat.ceil |t|) k t (by linarith [Nat.le_ceil |t|]) ht
  have hsol0 : rawSol 0 = x₀ := by rw [hsolEq 0 0 (by norm_num)]; exact hloc0 0
  have hsolDeriv (t : ℝ) : HasDerivAt rawSol (ymSpeed (rawSol t)) t := by
    let k : ℕ := Nat.ceil |t| + 1
    have hlt : |t| < (k : ℝ) + 1 := by dsimp only [k]; push_cast; linarith [Nat.le_ceil |t|]
    have hmem : Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith [(abs_lt.mp hlt).1]) (by linarith [(abs_lt.mp hlt).2])
    have hev : rawSol =ᶠ[𝓝 t] loc k :=
      Filter.eventually_of_mem hmem fun s hs => hsolEq k s (abs_le.mpr hs)
    have hd := hlocDeriv k t (abs_le.mp hlt.le)
    rw [hsolEq k t hlt.le]
    exact hd.congr_of_eventuallyEq hev
  let sol : ℝ → NonAbelianLinks n 3 × (Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ) :=
    fun t => (toLinks (rawSol t).1, toLinks (rawSol t).2)
  have hSolDyn : SU3YangMillsDynamics (fun t => (sol t).1) (fun t => (sol t).2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t a x
      have hI := (hInvOn rawSol hsol0 (-(|t| + 1)) (|t| + 1) (by linarith [abs_nonneg t])
        (by positivity) (fun s _ => hsolDeriv s)).2.1
      exact hI t (abs_le.mp (by linarith)) a x
    · intro t a x
      have hI := (hInvOn rawSol hsol0 (-(|t| + 1)) (|t| + 1) (by linarith [abs_nonneg t])
        (by positivity) (fun s _ => hsolDeriv s)).1
      exact hI t (abs_le.mp (by linarith)) a x
    · intro t a x i j
      exact ((hasDerivAt_rawYM_iff rawSol (ymSpeed (rawSol t)) t).mp (hsolDeriv t)).1 a x i j
    · intro t a x i j
      exact ((hasDerivAt_rawYM_iff rawSol (ymSpeed (rawSol t)) t).mp (hsolDeriv t)).2 a x i j
  refine ⟨sol, ⟨by change (toLinks (rawSol 0).1, toLinks (rawSol 0).2) = (U₀, E₀); rw [hsol0]; rfl, hSolDyn⟩, ?_⟩
  rintro sol' ⟨h0', hdyn'⟩
  let raw' : ℝ → RawYMState n := fun t => (ofLinks (sol' t).1, ofLinks (sol' t).2)
  have hraw0' : raw' 0 = x₀ := by
    show (ofLinks (sol' 0).1, ofLinks (sol' 0).2) = (ofLinks U₀, ofLinks E₀)
    rw [h0']
  have hrawDeriv' (t : ℝ) : HasDerivAt raw' (ymSpeed (raw' t)) t :=
    (hasDerivAt_rawYM_iff raw' (ymSpeed (raw' t)) t).mpr ⟨hdyn'.2.2.1 t, hdyn'.2.2.2 t⟩
  funext t
  have heq := hUniqueIcc (|t| + 1) (by positivity) raw' rawSol hraw0' hsol0
    (fun s _ => hrawDeriv' s) (fun s _ => hsolDeriv s) t (abs_le.mp (by linarith))
  exact Prod.ext
    (funext fun a => funext fun x => Matrix.ext fun i j => congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst heq) a) x) i) j)
    (funext fun a => funext fun x => Matrix.ext fun i j => congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd heq) a) x) i) j)

/-! ### 7. Konstruktywny świadek nieabelowy `SU(3)` (całkowite `SO(3) ⊂ SU(3)`) -/

def rotZ90 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -1, 0; 1, 0, 0; 0, 0, 1]

def rotX90 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, -1; 0, 1, 0]

def diagE0 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, -1, 0]

def witnessU0 : NonAbelianLinks n 3
  | ⟨0, _⟩, _ => rotZ90
  | ⟨1, _⟩, _ => rotX90
  | ⟨2, _⟩, _ => rotZ90

def witnessE0 : Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩, _ => diagE0
  | ⟨1, _⟩, _ => 0
  | ⟨2, _⟩, _ => -diagE0

omit [∀ a, NeZero (n a)] in
private theorem rotZ90_su3 : IsSU3Mat rotZ90 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZ90, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotZ90, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  · rw [Matrix.det_fin_three]; simp [rotZ90]

omit [∀ a, NeZero (n a)] in
private theorem rotX90_su3 : IsSU3Mat rotX90 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotX90, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotX90, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply]
  · rw [Matrix.det_fin_three]; simp [rotX90]

omit [∀ a, NeZero (n a)] in
private theorem diagE0_herm_tl : diagE0ᴴ = diagE0 ∧ Matrix.trace diagE0 = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagE0, Matrix.conjTranspose_apply]
  · simp [diagE0, Matrix.trace_diagonal, Fin.sum_univ_three]

/-- **Konstruktywny, prawdziwie nieabelowy świadek dynamiki Koguta–Susskinda `SU(3)` na dowolnym torusie `Sites n`:**
spełnia pełne `SU3YangMillsDynamics`, `ymGauss = 0` w każdej chwili `t : ℝ`,
niekomutujące łącza `[U_0, U_1] ≠ 0`, niekomutujące `[E_0, U_0] ≠ 0` oraz `wilsonPlaquetteAction = 3 > 0`. -/
theorem su3YM_nonabelian_witness :
    ∃ (U : ℝ → NonAbelianLinks n 3)
      (E : ℝ → Fin 3 → Sites n → Matrix (Fin 3) (Fin 3) ℂ),
      SU3YangMillsDynamics U E ∧
      (∀ t x, ymGauss (U t) (E t) x = 0) ∧
      (∃ t a b x y, U t a x * U t b y ≠ U t b y * U t a x) ∧
      (∃ t a x, E t a x * U t a x ≠ U t a x * E t a x) ∧
      (∃ t a b x, 0 < wilsonPlaquetteAction (U t) a b x) := by
  have hU0 : ∀ a x, IsSU3Mat (witnessU0 (n := n) a x) := by
    intro a x; fin_cases a
    · exact rotZ90_su3
    · exact rotX90_su3
    · exact rotZ90_su3
  have hE0 : ∀ a x, (witnessE0 (n := n) a x)ᴴ = witnessE0 a x ∧ Matrix.trace (witnessE0 (n := n) a x) = 0 := by
    intro a x; fin_cases a
    · exact diagE0_herm_tl
    · exact ⟨Matrix.conjTranspose_zero, Matrix.trace_zero _ _⟩
    · exact ⟨by simp [witnessE0, diagE0_herm_tl.1], by simp [witnessE0, diagE0_herm_tl.2]⟩
  obtain ⟨sol, ⟨h0, hDyn⟩, _⟩ := su3YM_global_well_posed (witnessU0 (n := n)) (witnessE0 (n := n)) hU0 hE0
  have h0U : (sol 0).1 = witnessU0 := congrArg Prod.fst h0
  have h0E : (sol 0).2 = witnessE0 := congrArg Prod.snd h0
  have hG0 (x : Sites n) : ymGauss (witnessU0 (n := n)) (witnessE0 (n := n)) x = 0 := by
    unfold ymGauss
    rw [Fin.sum_univ_three]
    change (diagE0 - rotZ90ᴴ * diagE0 * rotZ90) +
           ((0 : Matrix (Fin 3) (Fin 3) ℂ) - rotX90ᴴ * 0 * rotX90) +
           (-diagE0 - rotZ90ᴴ * (-diagE0) * rotZ90) = 0
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, sub_zero, add_zero]
    abel
  let x0 : Sites n := fun _ => 0
  refine ⟨fun t => (sol t).1, fun t => (sol t).2, hDyn, ?_, ?_, ?_, ?_⟩
  · intro t x
    rw [su3YM_gauss_conserved _ _ hDyn t x, h0U, h0E, hG0 x]
  · refine ⟨0, 0, 1, x0, x0, ?_⟩
    dsimp only
    rw [h0U]
    intro hcomm
    have h02 := congrFun (congrFun hcomm 0) 2
    simp [witnessU0, rotZ90, rotX90, Matrix.mul_apply, Fin.sum_univ_three] at h02
  · refine ⟨0, 0, x0, ?_⟩
    dsimp only
    rw [h0U, h0E]
    intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [witnessU0, witnessE0, rotZ90, diagE0, Matrix.mul_apply, Fin.sum_univ_three] at h01
    norm_num at h01
  · refine ⟨0, 0, 1, x0, ?_⟩
    dsimp only
    rw [h0U]
    have hval : wilsonPlaquetteAction (witnessU0 (n := n)) 0 1 x0 = 3 := by
      unfold wilsonPlaquetteAction wilsonActionMat plaquette
      change (3 : ℝ) - (Matrix.trace (rotZ90 * rotX90 * rotZ90ᴴ * rotX90ᴴ)).re = 3
      have htr : Matrix.trace (rotZ90 * rotX90 * rotZ90ᴴ * rotX90ᴴ) = 0 := by
        have hZh : rotZ90ᴴ = !![0, 1, 0; -1, 0, 0; 0, 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ90, Matrix.conjTranspose_apply]
        have hXh : rotX90ᴴ = !![1, 0, 0; 0, 0, 1; 0, -1, 0] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [rotX90, Matrix.conjTranspose_apply]
        rw [hZh, hXh]
        simp [Matrix.trace, Fin.sum_univ_three, rotZ90, rotX90]
      rw [htr, Complex.zero_re, sub_zero]
    rw [hval]
    norm_num

end Lattice

#print axioms ymForce_hermitian
#print axioms ymForce_traceless
#print axioms det_fin3_deriv_eq_trace_mul_det
#print axioms su3YM_energy_conserved
#print axioms su3YM_gauss_conserved
#print axioms su3YM_gauge_covariant
#print axioms su3YM_global_well_posed
#print axioms su3YM_nonabelian_witness

end SeedCore.L5_SU3YangMillsDynamics
