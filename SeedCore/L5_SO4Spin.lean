import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Lie.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# Macierze spinu j = k/2

Baza jest uporządkowana od wagi najwyższej do najniższej. Przyjmujemy ℏ = 1.
Drabinki są sprzężone hermitowsko. Warunki brzegowe wynikają z zakresu indeksów.
Nawias macierzy to komutator `XY − YX`, dlatego w relacjach dla hermitowskich
obserwabli pojawia się `i`. Rzeczywiste generatory algebry Liego to `−i Jₐ`.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.L5_SO4Spin

open Matrix
open Complex (I)

attribute [local instance] LieRing.ofAssociativeRing

/-- Macierze działające na jednym czynniku reprezentacji o najwyższej wadze `k`. -/
abbrev Spin (k : ℕ) := Matrix (Fin (k+1)) (Fin (k+1)) ℂ

/-- Wartość własna `Jz` przy indeksie `r`. -/
def weight (k : ℕ) (r : Fin (k+1)) : ℂ := (k : ℂ) / 2 - r.val

/-- Nieujemny współczynnik między stanami o indeksach `r` i `r+1`. -/
def rung (k : ℕ) (r : Fin (k+1)) : ℂ :=
  (Real.sqrt (((r.val : ℝ) + 1) * (k - (r.val : ℝ))) : ℂ)

/-- Operator podnoszący wagę, czyli zmniejszający indeks bazowy o jeden. -/
def raising (k : ℕ) : Spin k :=
  Matrix.of fun r s => if r.val + 1 = s.val then rung k r else 0

/-- Operator obniżający wagę, sprzężony z podnoszącym. -/
def lowering (k : ℕ) : Spin k := (raising k)ᴴ

/-- Pierwsza składowa spinu. -/
def Jx (k : ℕ) : Spin k := (1 / 2 : ℂ) • (raising k + lowering k)

/-- Druga składowa spinu. -/
def Jy (k : ℕ) : Spin k := (-I / 2) • (raising k - lowering k)

/-- Trzecia składowa spinu w bazie wagowej. -/
def Jz (k : ℕ) : Spin k := diagonal (weight k)

/-- Trójka kartezjańska spinu. -/
def J (k : ℕ) : Fin 3 → Spin k := ![Jx k, Jy k, Jz k]

/-- Kwadrat współczynnika drabinki, także dla ostatniego indeksu. -/
theorem rung_mul (k : ℕ) (r : Fin (k+1)) :
    rung k r * rung k r = ((r.val : ℂ) + 1) * (k - (r.val : ℂ)) := by
  have hr : (r.val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp r.isLt
  unfold rung
  rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr hr))]
  push_cast
  rfl

/-- Każdy wewnętrzny szczebel jest niezerowy. -/
theorem rung_ne_zero (k : ℕ) (r : Fin (k+1)) (hr : r.val < k) : rung k r ≠ 0 := by
  have h : (r.val : ℝ) < k := by exact_mod_cast hr
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (mul_pos (by positivity) (sub_pos.mpr h))).ne'

/-- Współczynniki operatora podnoszącego. -/
theorem raising_apply (k : ℕ) (r s : Fin (k+1)) :
    raising k r s = if r.val + 1 = s.val then rung k r else 0 := rfl

/-- Współczynniki operatora obniżającego. -/
theorem lowering_apply (k : ℕ) (r s : Fin (k+1)) :
    lowering k r s = if s.val + 1 = r.val then rung k s else 0 := by
  rw [lowering, Matrix.conjTranspose_apply, raising_apply]
  split <;> simp [rung]

/-- Iloczyn podniesienia po obniżeniu, z uwzględnieniem dolnego końca drabinki. -/
theorem raising_lowering (k : ℕ) :
    raising k * lowering k =
      diagonal (fun r : Fin (k+1) => ((r.val : ℂ) + 1) * (k - (r.val : ℂ))) := by
  ext r s
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : r.val < k
  · let t : Fin (k+1) := ⟨r.val + 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · by_cases hrs : r = s
      · subst s
        simp only [raising_apply, lowering_apply, t, ite_true, rung_mul]
      · have ht : s.val + 1 ≠ t.val := fun e => hrs (Fin.ext (Nat.succ.inj e.symm))
        simp only [lowering_apply, ite_eq_right ht, mul_zero, ite_eq_right hrs]
    · intro u _ hu
      have ht : r.val + 1 ≠ u.val := fun e => hu (Fin.ext e.symm)
      rw [raising_apply, ite_eq_right ht, zero_mul]
  · have hr : r.val = k := by omega
    rw [hr, sub_self, mul_zero, ite_self]
    apply Finset.sum_eq_zero
    intro u _
    have ht : r.val + 1 ≠ u.val := by omega
    rw [raising_apply, ite_eq_right ht, zero_mul]

/-- Iloczyn obniżenia po podniesieniu, z uwzględnieniem górnego końca drabinki. -/
theorem lowering_raising (k : ℕ) :
    lowering k * raising k =
      diagonal (fun r : Fin (k+1) => (r.val : ℂ) * ((k : ℂ) + 1 - r.val)) := by
  ext r s
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : 0 < r.val
  · let t : Fin (k+1) := ⟨r.val - 1, by omega⟩
    have ht : t.val + 1 = r.val := by dsimp [t]; omega
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · by_cases hrs : r = s
      · subst s
        rw [lowering_apply, raising_apply, ite_eq_left ht, ite_eq_left rfl, rung_mul, ← ht]
        push_cast
        ring
      · have hts : t.val + 1 ≠ s.val := fun e => hrs (Fin.ext (ht.symm.trans e))
        rw [raising_apply, ite_eq_right hts, mul_zero, ite_eq_right hrs]
    · intro u _ hu
      have hur : u.val + 1 ≠ r.val := fun e => hu (Fin.ext (Nat.succ.inj (e.trans ht.symm)))
      rw [lowering_apply, ite_eq_right hur, zero_mul]
  · have hr : r.val = 0 := by omega
    rw [hr, Nat.cast_zero, zero_mul, ite_self]
    apply Finset.sum_eq_zero
    intro u _
    have ht : u.val + 1 ≠ r.val := by omega
    rw [lowering_apply, ite_eq_right ht, zero_mul]

/-- Komutator drabinek jest równy `2 Jz`. -/
theorem lie_raising_lowering (k : ℕ) :
    ⁅raising k, lowering k⁆ = (2 : ℂ) • Jz k := by
  rw [Ring.lie_def, raising_lowering, lowering_raising, diagonal_sub, Jz, ← diagonal_smul]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, weight]
  ring

/-- Podniesienie zwiększa wagę o jeden. -/
theorem lie_Jz_raising (k : ℕ) : ⁅Jz k, raising k⁆ = raising k := by
  ext r s
  rw [Ring.lie_def, Matrix.sub_apply, Jz, diagonal_mul, mul_diagonal, raising_apply]
  split
  next h => simp only [weight, ← h, Nat.cast_add, Nat.cast_one]; ring
  next => simp

/-- Obniżenie zmniejsza wagę o jeden. -/
theorem lie_Jz_lowering (k : ℕ) : ⁅Jz k, lowering k⁆ = -lowering k := by
  ext r s
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.neg_apply, Jz, diagonal_mul, mul_diagonal,
    lowering_apply]
  split
  next h => simp only [weight, ← h, Nat.cast_add, Nat.cast_one]; ring
  next => simp

/-- Wszystkie trzy składowe spinu są hermitowskie. -/
theorem J_hermitian (k : ℕ) (a : Fin 3) : (J k a).IsHermitian := by
  fin_cases a
  · change (Jx k)ᴴ = Jx k
    simp [Jx, lowering, add_comm]
  · change (Jy k)ᴴ = Jy k
    rw [Jy, lowering, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    simp only [Complex.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofNat]
    module
  · change (Jz k)ᴴ = Jz k
    rw [Jz, diagonal_conjTranspose]
    congr 1
    funext r
    simp [weight]

/-- Pierwsza cykliczna relacja spinu. -/
theorem lie_Jx_Jy (k : ℕ) : ⁅Jx k, Jy k⁆ = I • Jz k := by
  rw [Jx, Jy, smul_lie, lie_smul, add_lie, lie_sub, lie_sub, lie_self, lie_self,
    ← lie_skew (lowering k) (raising k), lie_raising_lowering]
  module

/-- Druga cykliczna relacja spinu. -/
theorem lie_Jy_Jz (k : ℕ) : ⁅Jy k, Jz k⁆ = I • Jx k := by
  rw [← lie_skew, Jx, Jy, lie_smul, lie_sub, lie_Jz_raising, lie_Jz_lowering]
  module

/-- Trzecia cykliczna relacja spinu. -/
theorem lie_Jz_Jx (k : ℕ) : ⁅Jz k, Jx k⁆ = I • Jy k := by
  rw [Jx, Jy, lie_smul, lie_add, lie_Jz_raising, lie_Jz_lowering, smul_smul,
    ← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg]
  simp only [sub_eq_add_neg]

/-- Suma kwadratów dwóch składowych poprzecznych wyrażona przez dowolną parę drabinek. -/
theorem transverse_identity {ι : Type} [Fintype ι] (P M : Matrix ι ι ℂ) :
    ((1/2 : ℂ) • (P + M)) * ((1/2 : ℂ) • (P + M)) +
      ((-I/2) • (P - M)) * ((-I/2) • (P - M)) = (1/2 : ℂ) • (P * M + M * P) := by
  have hc : (-I / 2) * (-I / 2) = -(1 / 4 : ℂ) := by
    rw [div_mul_div_comm, neg_mul_neg, Complex.I_mul_I]
    norm_num
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hc]
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  module

/-- Suma kwadratów dwóch składowych poprzecznych wyrażona przez drabinki. -/
theorem spin_transverse (k : ℕ) :
    Jx k * Jx k + Jy k * Jy k =
    (1 / 2 : ℂ) • (raising k * lowering k + lowering k * raising k) :=
  transverse_identity (raising k) (lowering k)

/-- Casimir na pojedynczym czynniku, bez ograniczania rozmiaru reprezentacji. -/
theorem spin_casimir (k : ℕ) :
    ∑ a, J k a * J k a = ((k : ℂ) / 2 * ((k : ℂ) / 2 + 1)) • (1 : Spin k) := by
  rw [Fin.sum_univ_three]
  change Jx k * Jx k + Jy k * Jy k + Jz k * Jz k = _
  rw [spin_transverse, raising_lowering, lowering_raising, Jz, diagonal_mul_diagonal,
    diagonal_add, ← diagonal_smul, diagonal_add, ← diagonal_one, ← diagonal_smul]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul, weight]
  ring

/-- Zorientowany symbol Levi-Civity, ze znakiem ustalonym przez iloczyn wektorowy. -/
def epsilon (a b c : Fin 3) : ℂ :=
  crossProduct (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) c

/-- Trzy cykliczne równania ustalają całą tablicę komutatorów. -/
theorem lie_table {ι : Type} [Fintype ι] [DecidableEq ι] (X : Fin 3 → Matrix ι ι ℂ)
    (hxy : ⁅X 0, X 1⁆ = I • X 2)
    (hyz : ⁅X 1, X 2⁆ = I • X 0)
    (hzx : ⁅X 2, X 0⁆ = I • X 1)
    (a b : Fin 3) :
    ⁅X a, X b⁆ = ∑ c, (I * epsilon a b c) • X c := by
  have hyx : ⁅X 1, X 0⁆ = -(I • X 2) := by rw [← lie_skew, hxy]
  have hzy : ⁅X 2, X 1⁆ = -(I • X 0) := by rw [← lie_skew, hyz]
  have hxz : ⁅X 0, X 2⁆ = -(I • X 1) := by rw [← lie_skew, hzx]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, epsilon, cross_apply, hxy, hyz, hzx, hyx, hzy, hxz]

/-- Relacje komutatorowe `su(2)` dla wszystkich par osi. -/
theorem lie_J_J (k : ℕ) (a b : Fin 3) :
    ⁅J k a, J k b⁆ = ∑ c, (I * epsilon a b c) • J k c :=
  lie_table (J k) (lie_Jx_Jy k) (lie_Jy_Jz k) (lie_Jz_Jx k) a b

/-- Generator będący komutatorem z czynnikiem `i` ma zerowy ślad. -/
theorem trace_of_lie {ι : Type} [Fintype ι] {X Y Z : Matrix ι ι ℂ}
    (h : ⁅X, Y⁆ = I • Z) : trace Z = 0 := by
  have ht := congrArg trace h
  rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self, trace_smul, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left Complex.I_ne_zero

/-- Wszystkie trzy składowe są bezśladowe. -/
theorem J_trace (k : ℕ) (a : Fin 3) : trace (J k a) = 0 := by
  fin_cases a
  · exact trace_of_lie (lie_Jy_Jz k)
  · exact trace_of_lie (lie_Jz_Jx k)
  · exact trace_of_lie (lie_Jx_Jy k)

/-! ## Rzeczywista algebra macierzy antyhermitowskich -/

/-- Algebra `su(k+1)` z dosłownym komutatorem macierzy. -/
def specialUnitaryLie (k : ℕ) : LieSubalgebra ℝ (Spin k) where
  carrier := {X | Xᴴ = -X ∧ trace X = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hx, tx⟩ ⟨hy, ty⟩
    exact ⟨by rw [conjTranspose_add, hx, hy, neg_add], by rw [trace_add, tx, ty, add_zero]⟩
  smul_mem' := by
    rintro c X ⟨hx, tx⟩
    exact ⟨by rw [conjTranspose_smul, hx, star_trivial, smul_neg],
      by rw [trace_smul, tx, smul_zero]⟩
  lie_mem' := by
    rintro X Y ⟨hx, _⟩ ⟨hy, _⟩
    constructor
    · rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hx, hy,
        neg_mul_neg, neg_mul_neg, neg_sub]
    · rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]

/-- Źródłem reprezentacji jest pełne rzeczywiste `su(2)` w rozmiarze dwa. -/
abbrev su2 := specialUnitaryLie 1

/-- Ustalone generatory `−i σₐ / 2` w konwencji antyhermitowskiej. -/
def axis (a : Fin 3) : su2 :=
  ⟨(-I) • J 1 a, by
    constructor
    · rw [conjTranspose_smul, (J_hermitian 1 a).eq, Complex.star_def, map_neg,
        Complex.conj_I, neg_neg, neg_smul, neg_neg]
    · rw [trace_smul, J_trace, smul_zero]⟩

/-- Wzór macierzowy w bazie `(H,E,F) = (2 Jz,J₊,J₋)`. -/
def spinAction (k : ℕ) (X : Spin 1) : Spin k :=
  (2 * X 0 0) • Jz k + X 0 1 • raising k + X 1 0 • lowering k

/-- Dwa elementy diagonalne macierzy z `su(2)` są przeciwne. -/
theorem su2_diagonal (X : su2) : X.val 1 1 = - X.val 0 0 := by
  apply eq_neg_of_add_eq_zero_right
  rw [← trace_fin_two]
  exact X.property.2

/-- Sprzężenie współczynnika zamienia indeksy i zmienia znak. -/
theorem su2_star (X : su2) (r s : Fin 2) : star (X.val r s) = -X.val s r := by
  have h : X.valᴴ = -X.val := X.property.1
  exact congrArg (fun M => M s r) h

/-- Wpis iloczynu w wymiarze dwa. -/
theorem spin_one_mul (X Y : Spin 1) (r s : Fin (1+1)) :
    (X * Y) r s = X r 0 * Y 0 s + X r 1 * Y 1 s := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Zachowanie nawiasu na wszystkich elementach algebry, również dla `k = 0`. -/
theorem spinAction_lie (k : ℕ) (X Y : su2) :
    spinAction k ⁅X.val, Y.val⁆ = ⁅spinAction k X.val, spinAction k Y.val⁆ := by
  have hez : ⁅raising k, Jz k⁆ = -raising k := by rw [← lie_skew, lie_Jz_raising]
  have hfz : ⁅lowering k, Jz k⁆ = lowering k := by rw [← lie_skew, lie_Jz_lowering, neg_neg]
  have hfe : ⁅lowering k, raising k⁆ = -((2 : ℂ) • Jz k) := by
    rw [← lie_skew, lie_raising_lowering]
  rw [Ring.lie_def X.val Y.val]
  simp only [spinAction, Matrix.sub_apply, spin_one_mul, su2_diagonal,
    add_lie, lie_add, smul_lie, lie_smul, lie_self, lie_Jz_raising, lie_Jz_lowering,
    lie_raising_lowering, hez, hfz, hfe]
  module

/-- Przedstawienie algebry Liego przez macierze zespolone. -/
def spinLie (k : ℕ) : su2 →ₗ⁅ℝ⁆ Spin k where
  toFun X := spinAction k X.val
  map_add' X Y := by
    change spinAction k (X.val + Y.val) = _
    simp only [spinAction, Matrix.add_apply, mul_add, add_smul]
    abel
  map_smul' c X := by
    change spinAction k (c • X.val) = c • spinAction k X.val
    simp only [spinAction, Matrix.smul_apply, mul_smul_comm, smul_assoc, smul_add]
  map_lie' := fun {X Y} => spinAction_lie k X Y

/-- Obraz jest antyhermitowski i bezśladowy. -/
theorem spinLie_mem (k : ℕ) (X : su2) : spinLie k X ∈ specialUnitaryLie k := by
  change (spinAction k X.val)ᴴ = -spinAction k X.val ∧ trace (spinAction k X.val) = 0
  have hz : (Jz k)ᴴ = Jz k := (J_hermitian k 2).eq
  constructor
  · have hf : (lowering k)ᴴ = raising k := conjTranspose_conjTranspose _
    have he : (raising k)ᴴ = lowering k := rfl
    simp only [spinAction, conjTranspose_add, conjTranspose_smul, hz, he, hf, star_mul,
      su2_star, star_ofNat]
    module
  · have hz' : trace (Jz k) = 0 := J_trace k 2
    have he : trace (raising k) = 0 := by
      simp [Matrix.trace, Matrix.diag, raising_apply]
    have hf : trace (lowering k) = 0 := by
      simp [Matrix.trace, Matrix.diag, lowering_apply]
    simp only [spinAction, trace_add, trace_smul, hz', he, hf, smul_zero, add_zero]

/-- Normalizacja w kierunkach kartezjańskich zgadza się z macierzami Pauliego. -/
theorem spinLie_axis (k : ℕ) (a : Fin 3) : spinLie k (axis a) = (-I) • J k a := by
  change spinAction k ((-I) • J 1 a) = _
  fin_cases a <;>
    norm_num [spinAction, J, Jx, Jy, Jz, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      raising_apply, lowering_apply, diagonal_apply, rung, weight] <;> module

/-! ## Wierność dla spinu dodatniego -/

/-- Dwa wpisy w pierwszym wierszu wyznaczają współrzędne generatora. -/
theorem spinLie_corner (k : ℕ) (hk : 0 < k) (X : su2) :
    spinLie k X 0 0 = (k : ℂ) * X.val 0 0 ∧
    spinLie k X 0 ⟨1,by omega⟩ = rung k 0 * X.val 0 1 := by
  change spinAction k X.val 0 0 = _ ∧ spinAction k X.val 0 ⟨1,by omega⟩ = _
  have hn : (0 : Fin (k+1)) ≠ ⟨1,by omega⟩ := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  simp [spinAction, Matrix.smul_apply, Matrix.add_apply, raising_apply, lowering_apply, Jz,
    hn, weight]
  constructor <;> ring

/-- Każdy dodatni spin daje wierną reprezentację algebry Liego. -/
theorem spinLie_injective (k : ℕ) (hk : 0 < k) : Function.Injective (spinLie k) := by
  intro X Y h
  have ha := congrArg (fun M : Spin k => M 0 0) h
  have hb := congrArg (fun M : Spin k => M 0 ⟨1,by omega⟩) h
  rw [(spinLie_corner k hk X).1, (spinLie_corner k hk Y).1] at ha
  rw [(spinLie_corner k hk X).2, (spinLie_corner k hk Y).2] at hb
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k : ℂ) ≠ 0) ha
  have hf := mul_left_cancel₀ (rung_ne_zero k 0 hk) hb
  have hg : X.val 1 0 = Y.val 1 0 := by
    have hh := congrArg star hf
    rw [su2_star, su2_star] at hh
    exact neg_injective hh
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact he
  · exact hf
  · exact hg
  · exact (su2_diagonal X).trans ((congrArg Neg.neg he).trans (su2_diagonal Y).symm)

/-- Spin zerowy działa trywialnie. -/
theorem spinLie_ground (X : su2) : spinLie 0 X = 0 := by
  change spinAction 0 X.val = _
  ext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst i j
  norm_num [spinAction, Jz, Matrix.smul_apply, Matrix.add_apply, raising_apply,
    lowering_apply, weight]

/-! ## Generowanie pełnej algebry endomorfizmów -/

/-- Różne pozycje w bazie mają różne wagi. -/
theorem weight_injective (k : ℕ) : Function.Injective (weight k) := by
  intro i j h
  apply Fin.ext
  apply Nat.cast_injective (R := ℂ)
  unfold weight at h
  rw [← sub_sub_cancel ((k : ℂ)/2) (i.val : ℂ), h, sub_sub_cancel]

/-- Projektory na współrzędne uzyskujemy, zerując po kolei pozostałe wagi. -/
theorem weight_projector_mem (k : ℕ) (S : Subalgebra ℂ (Spin k)) (hz : Jz k ∈ S)
    (i : Fin (k+1)) : Matrix.single i i (1 : ℂ) ∈ S := by
  have build (s : Finset (Fin (k+1))) :
      ∃ d : Fin (k+1) → ℂ, diagonal d ∈ S ∧ d i = 1 ∧ ∀ j ∈ s, j ≠ i → d j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by rw [diagonal_one]; exact S.one_mem, rfl, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨d, hd, hi, hs⟩ := ih
      by_cases h : j = i
      · exact ⟨d, hd, hi, by
          intro r hr hr'
          exact hs r ((Finset.mem_insert.mp hr).resolve_left (h ▸ hr')) hr'⟩
      let c := (weight k i - weight k j)⁻¹
      have hc : weight k i - weight k j ≠ 0 :=
        sub_ne_zero.mpr (fun e => h ((weight_injective k e).symm))
      refine ⟨fun r => c * (weight k r - weight k j) * d r, ?_, ?_, ?_⟩
      · have ht := S.mul_mem (S.smul_mem (S.sub_mem hz (S.smul_mem S.one_mem (weight k j))) c) hd
        rw [Jz, ← diagonal_one, ← diagonal_smul, diagonal_sub, ← diagonal_smul,
          diagonal_mul_diagonal] at ht
        simp only [Pi.smul_apply, smul_eq_mul, mul_one] at ht
        exact ht
      · dsimp only
        rw [hi, mul_one]
        exact inv_mul_cancel₀ hc
      · intro r hr hr'
        dsimp only
        rcases Finset.mem_insert.mp hr with rfl | hr
        · rw [sub_self, mul_zero, zero_mul]
        · rw [hs r hr hr', mul_zero]
  obtain ⟨d, hd, hi, hs⟩ := build Finset.univ
  have he : d = Pi.single i 1 := by
    funext j
    rw [Pi.single_apply]
    by_cases h : j = i
    · subst j
      exact hi.trans (ite_eq_left rfl).symm
    · exact (hs j (Finset.mem_univ _) h).trans (ite_eq_right h).symm
  rwa [he, diagonal_single] at hd

/-- Z niezerowego wpisu i dwóch projektorów otrzymujemy jednostkę macierzową. -/
theorem spin_unit_of_entry (k : ℕ) (S : Subalgebra ℂ (Spin k)) (hz : Jz k ∈ S)
    (X : Spin k) (hx : X ∈ S) (i j : Fin (k+1)) (h : X i j ≠ 0) :
    Matrix.single i j (1 : ℂ) ∈ S := by
  have ht := S.smul_mem (S.mul_mem (S.mul_mem (weight_projector_mem k S hz i) hx)
    (weight_projector_mem k S hz j)) (X i j)⁻¹
  rwa [single_mul_mul_single, one_mul, mul_one, smul_single, smul_eq_mul, inv_mul_cancel₀ h] at ht

/-- W obu kierunkach między sąsiednimi stanami `Jx` ma niezerowy wpis. -/
theorem Jx_adjacent (k : ℕ) (i : Fin k) :
    Jx k i.castSucc i.succ ≠ 0 ∧ Jx k i.succ i.castSucc ≠ 0 := by
  have hn := rung_ne_zero k i.castSucc i.isLt
  have h : i.val + 1 + 1 ≠ i.val := by omega
  simp only [Jx, Matrix.smul_apply, Matrix.add_apply, raising_apply, lowering_apply,
    Fin.val_castSucc, Fin.val_succ, ite_true, ite_eq_right h, add_zero, zero_add, smul_eq_mul]
  exact ⟨mul_ne_zero (by norm_num) hn, mul_ne_zero (by norm_num) hn⟩

/-- Wystarczą `Jx` i `Jz`, aby uzyskać każdą jednostkę macierzową. -/
theorem spin_units_mem (k : ℕ) (S : Subalgebra ℂ (Spin k)) (hx : Jx k ∈ S) (hz : Jz k ∈ S)
    (i j : Fin (k+1)) : Matrix.single i j (1 : ℂ) ∈ S := by
  have chain (r : Fin (k+1)) :
      Matrix.single r 0 (1 : ℂ) ∈ S ∧ Matrix.single 0 r (1 : ℂ) ∈ S := by
    induction r using Fin.induction with
    | zero => exact ⟨weight_projector_mem k S hz 0, weight_projector_mem k S hz 0⟩
    | succ r ih =>
      obtain ⟨hu, hd⟩ := Jx_adjacent k r
      have ha := spin_unit_of_entry k S hz (Jx k) hx _ _ hu
      have hb := spin_unit_of_entry k S hz (Jx k) hx _ _ hd
      constructor
      · simpa only [single_mul_single_same, mul_one] using S.mul_mem hb ih.1
      · simpa only [single_mul_single_same, mul_one] using S.mul_mem ih.2 ha
  simpa only [single_mul_single_same, mul_one] using S.mul_mem (chain i).1 (chain j).2

/-- Jednostki macierzowe rozpinają całą zespoloną algebrę macierzy. -/
theorem full_of_units {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Subalgebra ℂ (Matrix ι ι ℂ)) (h : ∀ i j, Matrix.single i j (1 : ℂ) ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro X _
  rw [matrix_eq_sum_single X]
  apply S.sum_mem
  intro i _
  apply S.sum_mem
  intro j _
  simpa only [smul_single, smul_eq_mul, mul_one] using S.smul_mem (h i j) (X i j)

/-- W szczególności algebra generowana przez spin jest pełna dla każdego `k`. -/
theorem spin_generates (k : ℕ) (S : Subalgebra ℂ (Spin k)) (hx : Jx k ∈ S) (hz : Jz k ∈ S) :
    S = ⊤ :=
  full_of_units S (spin_units_mem k S hx hz)

/-- Algebra wszystkich macierzy zachowujących daną podprzestrzeń zespoloną. -/
def preserving {ι : Type} [Fintype ι] [DecidableEq ι] (W : Submodule ℂ (ι → ℂ)) :
    Subalgebra ℂ (Matrix ι ι ℂ) where
  carrier := {X | ∀ v ∈ W, X *ᵥ v ∈ W}
  add_mem' := by
    intro X Y hx hy v hv
    rw [add_mulVec]
    exact W.add_mem (hx v hv) (hy v hv)
  mul_mem' := by
    intro X Y hx hy v hv
    rw [← mulVec_mulVec]
    exact hx _ (hy v hv)
  algebraMap_mem' := by
    intro c v hv
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec]
    exact W.smul_mem c hv

/-- Tylko podprzestrzenie trywialne są niezmiennicze względem wszystkich macierzy. -/
theorem trivial_of_preserving_top {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ (ι → ℂ)) (h : preserving W = ⊤) : W = ⊥ ∨ W = ⊤ := by
  by_cases hw : W = ⊥
  · exact Or.inl hw
  obtain ⟨v, hv, hn⟩ := W.ne_bot_iff.mp hw
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hzero
    exact hn (funext hzero)
  refine Or.inr (Submodule.eq_top_iff'.mpr ?_)
  intro w
  let X : Matrix ι ι ℂ := Matrix.of fun r s => if s = i then w r / v i else 0
  have hx : X ∈ preserving W := by rw [h]; trivial
  have hXv : X *ᵥ v = w := by
    funext r
    simp [X, Matrix.mulVec, dotProduct, ite_mul, div_mul_cancel₀ _ hi]
  exact hXv ▸ (show X *ᵥ v ∈ W from hx v hv)

/-- Nieprzywiedlność pojedynczego czynnika nad `ℂ`. -/
theorem spin_irreducible (k : ℕ) (W : Submodule ℂ (Fin (k+1) → ℂ))
    (h : ∀ a v, v ∈ W → J k a *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  trivial_of_preserving_top W (spin_generates k (preserving W) (h 0) (h 2))

end SeedCore.L5_SO4Spin
end

namespace SeedCore.L5_SO4Spin

/-! ## Audyt zależności -/

#print axioms Spin
#print axioms weight
#print axioms rung
#print axioms raising
#print axioms lowering
#print axioms Jx
#print axioms Jy
#print axioms Jz
#print axioms J
#print axioms rung_mul
#print axioms rung_ne_zero
#print axioms raising_apply
#print axioms lowering_apply
#print axioms raising_lowering
#print axioms lowering_raising
#print axioms lie_raising_lowering
#print axioms lie_Jz_raising
#print axioms lie_Jz_lowering
#print axioms J_hermitian
#print axioms lie_Jx_Jy
#print axioms lie_Jy_Jz
#print axioms lie_Jz_Jx
#print axioms transverse_identity
#print axioms spin_transverse
#print axioms spin_casimir
#print axioms epsilon
#print axioms lie_table
#print axioms lie_J_J
#print axioms trace_of_lie
#print axioms J_trace
#print axioms specialUnitaryLie
#print axioms su2
#print axioms axis
#print axioms spinAction
#print axioms su2_diagonal
#print axioms su2_star
#print axioms spin_one_mul
#print axioms spinAction_lie
#print axioms spinLie
#print axioms spinLie_mem
#print axioms spinLie_axis
#print axioms spinLie_corner
#print axioms spinLie_injective
#print axioms spinLie_ground
#print axioms weight_injective
#print axioms weight_projector_mem
#print axioms spin_unit_of_entry
#print axioms Jx_adjacent
#print axioms spin_units_mem
#print axioms full_of_units
#print axioms spin_generates
#print axioms preserving
#print axioms trivial_of_preserving_top
#print axioms spin_irreducible

end SeedCore.L5_SO4Spin
