import SeedCore.L3_LatticeNonAbelian
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SeedCore.L5_WilsonLoopsAndConfinementBase — Niezmiennicze prostokątne pętle Wilsona `W(R, S)` dla `U(N)`/`SU(2)`/`SU(3)` i algebra ilorazu Creutza

Fala 13, Moduł 2 (Etap 3, Blok 4 planu ataku — formalna baza kwantowego sektora cechowania z `L3_LatticeNonAbelian`):

1. **Transport równoległy po liniach kratowych (`shiftAxis`, `axisTransport`):**
   - `axisTransport_unitary`: iloczyn `k` kolejnych łączy unitarnych pozostaje unitarny.
   - `axisTransport_gauge_covariant`: `T'_a(k, x) = G(x) · T_a(k, x) · G(x + k e_a)ᴴ`.
2. **Prostokątna pętla Wilsona `wilsonRectLoop U a b R S x` dla dowolnych wymiarów `R, S : ℕ` i grupy `U(N)` (w tym `SU(2)`, `SU(3)`):**
   - `wilsonRectLoop_one_one`: dla `R = 1, S = 1` redukuje się dokładnie do plakietki `L3_LatticeNonAbelian.plaquette`.
   - `wilsonRectLoop_unitary`: pętla Wilsona jest macierzą unitarną.
   - `wilsonRectLoop_gauge_covariant`: `W'_{ab}(R, S, x) = G(x) · W_{ab}(R, S, x) · G(x)ᴴ`.
   - `wilsonLoopObs_gauge_invariant`: ślad `Re Tr(W_{ab}(R, S, x))` jest ściśle niezmienniczy przy lokalnym cechowaniu `G : GaugeField n N`.
   - `wilsonLoopObs_abs_le`: dla dowolnego pola unitarnego `|Re Tr(W_{ab}(R, S, x))| ≤ N` (znormalizowana pętla leży w `[-1, 1]`).
3. **Algebra ilorazu Creutza (`creutzRatio_area_perimeter_exact`):**
   - Dla dowolnego prawa powierzchniowo-obwodowego `W(R, T) = C · exp(-(σ R T + μ (R + T)))` (`C > 0`),
     iloraz Creutza `-log((W(R+1,T+1) W(R,T)) / (W(R+1,T) W(R,T+1)))` znosi dokładnie stałą `C`
     i człon obwodowy `μ`, zwracając dokładnie napięcie struny `σ`.
   - Uwaga metodologiczna: tożsamość Creutza jest twierdzeniem algebraicznym o ansatzu powierzchniowo-obwodowym;
     wartość `σ > 0` w kwantowej próżni `SU(2)`/`SU(3)` pochodzi z 4D symulacji Monte Carlo (Etap 3B).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_WilsonLoopsAndConfinementBase

open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open Matrix
open scoped BigOperators

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Przesunięcie o `k` kroków i transport równoległy wzdłuż osi `a` -/

/-- Przesunięcie węzła `x : Sites n` o `k : ℕ` kroków w kierunku osi `a`. -/
def shiftAxis (a : Fin 3) : ℕ → Sites n → Sites n
  | 0, x => x
  | k + 1, x => after a (shiftAxis a k x)

theorem shiftAxis_zero (a : Fin 3) (x : Sites n) : shiftAxis a 0 x = x := rfl

theorem shiftAxis_one (a : Fin 3) (x : Sites n) : shiftAxis a 1 x = after a x := rfl

theorem shiftAxis_succ (a : Fin 3) (k : ℕ) (x : Sites n) :
    shiftAxis a (k + 1) x = after a (shiftAxis a k x) := rfl

theorem shiftAxis_after_comm (a b : Fin 3) (k : ℕ) (x : Sites n) :
    shiftAxis a k (after b x) = after b (shiftAxis a k x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftAxis_succ, ih, SeedCore.L3_LatticeHodge.after_comm]

theorem shiftAxis_comm (a b : Fin 3) (R S : ℕ) (x : Sites n) :
    shiftAxis a R (shiftAxis b S x) = shiftAxis b S (shiftAxis a R x) := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [shiftAxis_succ, ih, shiftAxis_after_comm]

/-- Uporządkowany iloczyn `k` łączy `U a` od `x` do `shiftAxis a k x`. -/
def axisTransport {N : ℕ} (U : NonAbelianLinks n N) (a : Fin 3) :
    ℕ → Sites n → Matrix (Fin N) (Fin N) ℂ
  | 0, _ => 1
  | k + 1, x => axisTransport U a k x * U a (shiftAxis a k x)

theorem axisTransport_one {N : ℕ} (U : NonAbelianLinks n N) (a : Fin 3) (x : Sites n) :
    axisTransport U a 1 x = U a x := by
  simp [axisTransport, shiftAxis]

private lemma isUnitary_one {N : ℕ} : IsUnitaryMat (1 : Matrix (Fin N) (Fin N) ℂ) :=
  ⟨by simp, by simp⟩

private lemma isUnitary_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (A * B) :=
  ⟨by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A B, hA.1,
          Matrix.one_mul, hB.1],
   by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ Aᴴ, hB.2,
          Matrix.one_mul, hA.2]⟩

private lemma isUnitary_conjTranspose {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsUnitaryMat A) : IsUnitaryMat Aᴴ :=
  ⟨by rw [Matrix.conjTranspose_conjTranspose]; exact hA.2,
   by rw [Matrix.conjTranspose_conjTranspose]; exact hA.1⟩

theorem axisTransport_unitary {N : ℕ} {U : NonAbelianLinks n N}
    (hU : ∀ c y, IsUnitaryMat (U c y)) (a : Fin 3) (k : ℕ) (x : Sites n) :
    IsUnitaryMat (axisTransport U a k x) := by
  induction k with
  | zero => exact isUnitary_one
  | succ k ih => exact isUnitary_mul ih (hU a (shiftAxis a k x))

/-- **Kowariancja transportu równoległego wzdłuż osi `a` pod lokalnym cechowaniem `U(N)`:**
`T'_a(k, x) = G(x) · T_a(k, x) · G(x + k e_a)ᴴ`. -/
theorem axisTransport_gauge_covariant {N : ℕ} (G : GaugeField n N)
    (hG : ∀ y, IsUnitaryMat (G y)) (U : NonAbelianLinks n N)
    (a : Fin 3) (k : ℕ) (x : Sites n) :
    axisTransport (nonAbelianGaugeTransform G U) a k x =
      G x * axisTransport U a k x * (G (shiftAxis a k x))ᴴ := by
  induction k with
  | zero =>
    simp only [axisTransport, shiftAxis, Matrix.mul_one, (hG x).2]
  | succ k ih =>
    simp only [axisTransport, shiftAxis_succ, ih, nonAbelianGaugeTransform]
    calc G x * axisTransport U a k x * (G (shiftAxis a k x))ᴴ *
          (G (shiftAxis a k x) * U a (shiftAxis a k x) * (G (after a (shiftAxis a k x)))ᴴ)
        = G x * axisTransport U a k x *
            ((G (shiftAxis a k x))ᴴ * G (shiftAxis a k x)) *
            U a (shiftAxis a k x) * (G (after a (shiftAxis a k x)))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = G x * (axisTransport U a k x * U a (shiftAxis a k x)) *
            (G (after a (shiftAxis a k x)))ᴴ := by
          rw [(hG (shiftAxis a k x)).1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-! ### 2. Prostokątna pętla Wilsona `W(R, S)` i jej lokalna niezmienniczość cechowania -/

/-- Prostokątna pętla Wilsona wymiaru `R × S` w płaszczyźnie `(a, b)` zaczepiona w węźle `x`. -/
def wilsonRectLoop {N : ℕ} (U : NonAbelianLinks n N) (a b : Fin 3) (R S : ℕ) (x : Sites n) :
    Matrix (Fin N) (Fin N) ℂ :=
  axisTransport U a R x *
  axisTransport U b S (shiftAxis a R x) *
  (axisTransport U a R (shiftAxis b S x))ᴴ *
  (axisTransport U b S x)ᴴ

theorem wilsonRectLoop_one_one {N : ℕ} (U : NonAbelianLinks n N) (a b : Fin 3) (x : Sites n) :
    wilsonRectLoop U a b 1 1 x = plaquette U a b x := by
  simp [wilsonRectLoop, plaquette, axisTransport_one, shiftAxis_one]

theorem wilsonRectLoop_unitary {N : ℕ} {U : NonAbelianLinks n N}
    (hU : ∀ c y, IsUnitaryMat (U c y)) (a b : Fin 3) (R S : ℕ) (x : Sites n) :
    IsUnitaryMat (wilsonRectLoop U a b R S x) :=
  isUnitary_mul
    (isUnitary_mul
      (isUnitary_mul (axisTransport_unitary hU a R x) (axisTransport_unitary hU b S (shiftAxis a R x)))
      (isUnitary_conjTranspose (axisTransport_unitary hU a R (shiftAxis b S x))))
    (isUnitary_conjTranspose (axisTransport_unitary hU b S x))

/-- **Lokalna kowariancja cechowania prostokątnej pętli Wilsona `W(R, S)`:**
`W'_{ab}(R, S, x) = G(x) · W_{ab}(R, S, x) · G(x)ᴴ`. -/
theorem wilsonRectLoop_gauge_covariant {N : ℕ} (G : GaugeField n N)
    (hG : ∀ y, IsUnitaryMat (G y)) (U : NonAbelianLinks n N)
    (a b : Fin 3) (R S : ℕ) (x : Sites n) :
    wilsonRectLoop (nonAbelianGaugeTransform G U) a b R S x =
      G x * wilsonRectLoop U a b R S x * (G x)ᴴ := by
  unfold wilsonRectLoop
  rw [axisTransport_gauge_covariant G hG U a R x,
      axisTransport_gauge_covariant G hG U b S (shiftAxis a R x),
      axisTransport_gauge_covariant G hG U a R (shiftAxis b S x),
      axisTransport_gauge_covariant G hG U b S x]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [shiftAxis_comm a b R S x]
  have hc : ∀ (y : Sites n) (M : Matrix (Fin N) (Fin N) ℂ), (G y)ᴴ * (G y * M) = M :=
    fun y M => by rw [← Matrix.mul_assoc, (hG y).1, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hc]

/-- Obserwabla pętli Wilsona `Re Tr(W_{ab}(R, S, x))`. -/
def wilsonLoopObs {N : ℕ} (U : NonAbelianLinks n N) (a b : Fin 3) (R S : ℕ) (x : Sites n) : ℝ :=
  (Matrix.trace (wilsonRectLoop U a b R S x)).re

/-- **Ścisła lokalna niezmienniczość cechowania obserwabli pętli Wilsona `Re Tr W(R, S)`:**
zachodzi dla dowolnej grupy `U(N)` (w tym `SU(2)`, `SU(3)`), dowolnych `R, S : ℕ` i `Sites n`. -/
theorem wilsonLoopObs_gauge_invariant {N : ℕ} (G : GaugeField n N)
    (hG : ∀ y, IsUnitaryMat (G y)) (U : NonAbelianLinks n N)
    (a b : Fin 3) (R S : ℕ) (x : Sites n) :
    wilsonLoopObs (nonAbelianGaugeTransform G U) a b R S x = wilsonLoopObs U a b R S x := by
  unfold wilsonLoopObs
  rw [wilsonRectLoop_gauge_covariant G hG U a b R S x, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, (hG x).1, Matrix.one_mul]

/-- Elementarna granica śladu macierzy unitarnej: `|Re Tr(M)| ≤ N`. -/
theorem unitary_trace_re_abs_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsUnitaryMat M) :
    |(Matrix.trace M).re| ≤ (N : ℝ) := by
  have hdiag (i : Fin N) : |(M i i).re| ≤ 1 := by
    have hunit := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (A i i).re) hM.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at hunit
    have hterm (j : Fin N) : 0 ≤ (star (M j i) * M j i).re := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (M j i).re, sq_nonneg (M j i).im]
    have hle : (star (M i i) * M i i).re ≤ 1 := by
      rw [← hunit]
      exact Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
    have hsq : (M i i).re ^ 2 ≤ 1 := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hle
      nlinarith [sq_nonneg (M i i).im]
    nlinarith [abs_nonneg (M i i).re, sq_abs (M i i).re]
  calc |(Matrix.trace M).re|
      = |∑ i : Fin N, (M i i).re| := by simp [Matrix.trace, Complex.re_sum]
    _ ≤ ∑ i : Fin N, |(M i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hdiag i
    _ = (N : ℝ) := by simp

/-- **Ograniczoność obserwabli pętli Wilsona:** dla każdego pola unitarnego `|Re Tr W(R, S)| ≤ N`. -/
theorem wilsonLoopObs_abs_le {N : ℕ} {U : NonAbelianLinks n N}
    (hU : ∀ c y, IsUnitaryMat (U c y)) (a b : Fin 3) (R S : ℕ) (x : Sites n) :
    |wilsonLoopObs U a b R S x| ≤ (N : ℝ) :=
  unitary_trace_re_abs_le (wilsonRectLoop_unitary hU a b R S x)

end Lattice

/-! ### 3. Algebra ilorazu Creutza dla prawa powierzchniowo-obwodowego -/

/-- Iloraz Creutza izolujący napięcie struny `σ a²` z prostokątnych pętli Wilsona `W(R, T)`. -/
def creutzRatio (W : ℕ → ℕ → ℝ) (R T : ℕ) : ℝ :=
  -Real.log ((W (R + 1) (T + 1) * W R T) / (W (R + 1) T * W R (T + 1)))

/-- **Dokładne zniesienie stałej normalizacyjnej `C` i członu obwodowego `μ` w ilorazie Creutza:**
dla dowolnego prawa powierzchniowo-obwodowego `W(R, T) = C · exp(-(σ R T + μ (R + T)))` (`C > 0`)
iloraz Creutza zwraca dokładnie napięcie struny `σ`. -/
theorem creutzRatio_area_perimeter_exact {C σ μ : ℝ} (hC : 0 < C) (R T : ℕ) :
    creutzRatio (fun r t => C * Real.exp (-(σ * (r : ℝ) * (t : ℝ) + μ * ((r : ℝ) + (t : ℝ))))) R T = σ := by
  unfold creutzRatio
  have hCne : C ≠ 0 := hC.ne'
  have hratio :
      (C * Real.exp (-(σ * ((R + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) + μ * (((R + 1 : ℕ) : ℝ) + ((T + 1 : ℕ) : ℝ)))) *
       (C * Real.exp (-(σ * (R : ℝ) * (T : ℝ) + μ * ((R : ℝ) + (T : ℝ)))))) /
      (C * Real.exp (-(σ * ((R + 1 : ℕ) : ℝ) * (T : ℝ) + μ * (((R + 1 : ℕ) : ℝ) + (T : ℝ)))) *
       (C * Real.exp (-(σ * (R : ℝ) * ((T + 1 : ℕ) : ℝ) + μ * ((R : ℝ) + ((T + 1 : ℕ) : ℝ)))))) =
      Real.exp (-σ) := by
    have hnum :
        C * Real.exp (-(σ * ((R + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) + μ * (((R + 1 : ℕ) : ℝ) + ((T + 1 : ℕ) : ℝ)))) *
        (C * Real.exp (-(σ * (R : ℝ) * (T : ℝ) + μ * ((R : ℝ) + (T : ℝ))))) =
        (C * C) * Real.exp (
          -(σ * ((R + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) + μ * (((R + 1 : ℕ) : ℝ) + ((T + 1 : ℕ) : ℝ))) +
          -(σ * (R : ℝ) * (T : ℝ) + μ * ((R : ℝ) + (T : ℝ)))) := by
      rw [Real.exp_add]; ring
    have hden :
        C * Real.exp (-(σ * ((R + 1 : ℕ) : ℝ) * (T : ℝ) + μ * (((R + 1 : ℕ) : ℝ) + (T : ℝ)))) *
        (C * Real.exp (-(σ * (R : ℝ) * ((T + 1 : ℕ) : ℝ) + μ * ((R : ℝ) + ((T + 1 : ℕ) : ℝ))))) =
        (C * C) * Real.exp (
          -(σ * ((R + 1 : ℕ) : ℝ) * (T : ℝ) + μ * (((R + 1 : ℕ) : ℝ) + (T : ℝ))) +
          -(σ * (R : ℝ) * ((T + 1 : ℕ) : ℝ) + μ * ((R : ℝ) + ((T + 1 : ℕ) : ℝ)))) := by
      rw [Real.exp_add]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hCne hCne), ← Real.exp_sub]
    congr 1
    push_cast
    ring
  rw [hratio, Real.log_exp]
  ring

#print axioms shiftAxis_comm
#print axioms axisTransport_unitary
#print axioms axisTransport_gauge_covariant
#print axioms wilsonRectLoop_one_one
#print axioms wilsonRectLoop_unitary
#print axioms wilsonRectLoop_gauge_covariant
#print axioms wilsonLoopObs_gauge_invariant
#print axioms unitary_trace_re_abs_le
#print axioms wilsonLoopObs_abs_le
#print axioms creutzRatio_area_perimeter_exact

end SeedCore.L5_WilsonLoopsAndConfinementBase
