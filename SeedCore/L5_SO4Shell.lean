import SeedCore.L5_SO4Spin
import Mathlib.Algebra.Lie.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Algebraiczna powłoka n = k + 1

Na iloczynie tensorowym dwóch reprezentacji spinu `j = k/2` działają dwie
komutujące kopie `su(2)`. Indeks pary etykietuje wektor bazy tensorowej.
`A` oznacza **przeskalowany** wektor Rungego–Lenza na poziomie algebraicznym.
Nie utożsamiamy go z operatorem przed przeskalowaniem przez energię.
Nie zakładamy równania Schrödingera ani istnienia fizycznych stanów związanych.

Pierwsza część wyprowadza oba Casimiry chiralne, ortogonalność i twierdzenie
`casimir`. Druga wiąże `pairLie` z tensorami prostymi i dowodzi nieprzywiedlności.
Kolejna konstruuje wspólną bazę własną `L²` i `Lz`. Zmiana bazy `CG` jest
unitarna i rozkłada trzy operatory obrotu na bloki o spinach od zera do k.
W tej bazie elementy macierzowe `A` łączą dokładnie sąsiednie bloki orbitalne.
Nie zakładamy fizycznego mechanizmu przejść radiacyjnych.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.L5_SO4Shell
open SeedCore.L5_SO4Spin

open Matrix
open Complex (I)
open scoped Kronecker TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

/-- Baza iloczynu tensorowego `Vⱼ ⊗ Vⱼ`. -/
abbrev Index (k : ℕ) := Fin (k+1) × Fin (k+1)

/-- Przestrzeń zespolonych kolumn w bazie powłoki. -/
abbrev State (k : ℕ) := Index k → ℂ

/-- Macierze operatorów na powłoce. -/
abbrev Op (k : ℕ) := Matrix (Index k) (Index k) ℂ

/-- Liczba wektorów bazowych na powłoce. -/
theorem index_card (k : ℕ) : Fintype.card (Index k) = (k+1)^2 := by
  simp [Index, sq]

/-- Wymiar zespolony przestrzeni stanów, bez czynnika spinu elektronu. -/
theorem state_finrank (k : ℕ) : Module.finrank ℂ (State k) = (k+1)^2 := by
  rw [Module.finrank_pi, index_card]

/-- Włożenie algebry pierwszego czynnika, `X ↦ X ⊗ 1`. -/
def leftAlg (k : ℕ) : Spin k →ₐ[ℂ] Op k :=
  AlgHom.ofLinearMap ((kroneckerBilinear (R := ℂ)).flip (1 : Spin k))
    one_kronecker_one (by
      intro X Y
      change (X * Y) ⊗ₖ (1 : Spin k) = X ⊗ₖ (1 : Spin k) * Y ⊗ₖ (1 : Spin k)
      rw [← mul_kronecker_mul, one_mul])

/-- Włożenie algebry drugiego czynnika, `Y ↦ 1 ⊗ Y`. -/
def rightAlg (k : ℕ) : Spin k →ₐ[ℂ] Op k :=
  AlgHom.ofLinearMap (kroneckerBilinear (R := ℂ) (1 : Spin k))
    one_kronecker_one (by
      intro X Y
      change (1 : Spin k) ⊗ₖ (X * Y) = (1 : Spin k) ⊗ₖ X * (1 : Spin k) ⊗ₖ Y
      rw [← mul_kronecker_mul, one_mul])

/-- Wzór na działanie w pierwszym czynniku. -/
theorem leftAlg_apply (k : ℕ) (X : Spin k) : leftAlg k X = X ⊗ₖ (1 : Spin k) := rfl

/-- Wzór na działanie w drugim czynniku. -/
theorem rightAlg_apply (k : ℕ) (Y : Spin k) : rightAlg k Y = (1 : Spin k) ⊗ₖ Y := rfl

/-- Oba działania dają łącznie iloczyn Kroneckera. -/
theorem left_mul_right (k : ℕ) (X Y : Spin k) :
    leftAlg k X * rightAlg k Y = X ⊗ₖ Y := by
  rw [leftAlg_apply, rightAlg_apply, ← mul_kronecker_mul, mul_one, one_mul]

/-- Włożenia dwóch czynników komutują na wszystkich macierzach. -/
theorem left_right_commute (k : ℕ) (X Y : Spin k) :
    leftAlg k X * rightAlg k Y = rightAlg k Y * leftAlg k X := by
  rw [left_mul_right, leftAlg_apply, rightAlg_apply, ← mul_kronecker_mul, one_mul, mul_one]

/-- Komutator różnych czynników jest zerowy. -/
theorem lie_left_right (k : ℕ) (X Y : Spin k) : ⁅leftAlg k X, rightAlg k Y⁆ = 0 := by
  rw [Ring.lie_def, left_right_commute, sub_self]

/-- Pierwsza chiralność. -/
def Jplus (k : ℕ) (a : Fin 3) : Op k := leftAlg k (J k a)

/-- Druga chiralność. -/
def Jminus (k : ℕ) (a : Fin 3) : Op k := rightAlg k (J k a)

/-- Generatory diagonalnych obrotów. -/
def L (k : ℕ) (a : Fin 3) : Op k := Jplus k a + Jminus k a

/-- Przeskalowany wektor Rungego–Lenza. -/
def A (k : ℕ) (a : Fin 3) : Op k := Jplus k a - Jminus k a

/-- Suma kwadratów trzech składowych, ze zwykłym mnożeniem macierzy. -/
def square {k : ℕ} (X : Fin 3 → Op k) : Op k := ∑ a, X a * X a

/-- Odzyskanie pierwszej chiralności z sumy `L` i `A`. -/
theorem Jplus_eq (k : ℕ) (a : Fin 3) : Jplus k a = (1/2 : ℂ) • (L k a + A k a) := by
  unfold L A
  module

/-- Odzyskanie drugiej chiralności z różnicy `L` i `A`. -/
theorem Jminus_eq (k : ℕ) (a : Fin 3) : Jminus k a = (1/2 : ℂ) • (L k a - A k a) := by
  unfold L A
  module

/-- Hermitowskość pierwszej chiralności. -/
theorem Jplus_hermitian (k : ℕ) (a : Fin 3) : (Jplus k a).IsHermitian := by
  rw [IsHermitian, Jplus, leftAlg_apply, conjTranspose_kronecker, (J_hermitian k a).eq,
    conjTranspose_one]

/-- Hermitowskość drugiej chiralności. -/
theorem Jminus_hermitian (k : ℕ) (a : Fin 3) : (Jminus k a).IsHermitian := by
  rw [IsHermitian, Jminus, rightAlg_apply, conjTranspose_kronecker, (J_hermitian k a).eq,
    conjTranspose_one]

/-- Hermitowskość momentu pędu. -/
theorem L_hermitian (k : ℕ) (a : Fin 3) : (L k a).IsHermitian :=
  (Jplus_hermitian k a).add (Jminus_hermitian k a)

/-- Hermitowskość przeskalowanego wektora Rungego–Lenza. -/
theorem A_hermitian (k : ℕ) (a : Fin 3) : (A k a).IsHermitian :=
  (Jplus_hermitian k a).sub (Jminus_hermitian k a)

/-- Homomorfizm algebr zespolonych przenosi relacje spinu. -/
theorem lie_mapped_J (k : ℕ) (f : Spin k →ₐ[ℂ] Op k) (a b : Fin 3) :
    ⁅f (J k a), f (J k b)⁆ = ∑ c, (I * epsilon a b c) • f (J k c) := by
  have h := congrArg f (lie_J_J k a b)
  rw [Ring.lie_def, map_sub, map_mul, map_mul, map_sum] at h
  simp only [map_smul] at h
  exact h

/-- Pełna tablica pierwszej algebry chiralnej. -/
theorem lie_plus_plus (k : ℕ) (a b : Fin 3) :
    ⁅Jplus k a, Jplus k b⁆ = ∑ c, (I * epsilon a b c) • Jplus k c :=
  lie_mapped_J k (leftAlg k) a b

/-- Pełna tablica drugiej algebry chiralnej. -/
theorem lie_minus_minus (k : ℕ) (a b : Fin 3) :
    ⁅Jminus k a, Jminus k b⁆ = ∑ c, (I * epsilon a b c) • Jminus k c :=
  lie_mapped_J k (rightAlg k) a b

/-- Komutatory mieszane chiralności. -/
theorem lie_plus_minus (k : ℕ) (a b : Fin 3) : ⁅Jplus k a, Jminus k b⁆ = 0 :=
  lie_left_right k (J k a) (J k b)

/-- Komutatory mieszane chiralności w odwrotnej kolejności. -/
theorem lie_minus_plus (k : ℕ) (a b : Fin 3) : ⁅Jminus k a, Jplus k b⁆ = 0 := by
  rw [← lie_skew, lie_plus_minus, neg_zero]

/-- Pełna tablica `[Lₐ,Lᵦ] = i εₐᵦ𝒸 L𝒸`. -/
theorem lie_L_L (k : ℕ) (a b : Fin 3) :
    ⁅L k a, L k b⁆ = ∑ c, (I * epsilon a b c) • L k c := by
  simp only [L, add_lie, lie_add, lie_plus_plus, lie_minus_minus, lie_plus_minus,
    lie_minus_plus, add_zero, zero_add, smul_add, Finset.sum_add_distrib]

/-- Pełna tablica `[Lₐ,Aᵦ] = i εₐᵦ𝒸 A𝒸`. -/
theorem lie_L_A (k : ℕ) (a b : Fin 3) :
    ⁅L k a, A k b⁆ = ∑ c, (I * epsilon a b c) • A k c := by
  simp only [L, A, add_lie, lie_sub, lie_plus_plus, lie_minus_minus, lie_plus_minus,
    lie_minus_plus, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Pełna tablica `[Aₐ,Lᵦ] = i εₐᵦ𝒸 A𝒸`. -/
theorem lie_A_L (k : ℕ) (a b : Fin 3) :
    ⁅A k a, L k b⁆ = ∑ c, (I * epsilon a b c) • A k c := by
  simp only [L, A, sub_lie, lie_add, lie_plus_plus, lie_minus_minus, lie_plus_minus,
    lie_minus_plus, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Pełna tablica `[Aₐ,Aᵦ] = i εₐᵦ𝒸 L𝒸`. -/
theorem lie_A_A (k : ℕ) (a b : Fin 3) :
    ⁅A k a, A k b⁆ = ∑ c, (I * epsilon a b c) • L k c := by
  simp only [A, L, sub_lie, lie_sub, lie_plus_plus, lie_minus_minus, lie_plus_minus,
    lie_minus_plus, sub_zero, zero_sub, sub_neg_eq_add, smul_add, Finset.sum_add_distrib]

/-- Homomorfizm algebr zespolonych przenosi również Casimir. -/
theorem square_mapped_J (k : ℕ) (f : Spin k →ₐ[ℂ] Op k) :
    square (fun a => f (J k a)) =
      ((k : ℂ) / 2 * ((k : ℂ) / 2 + 1)) • (1 : Op k) := by
  have h := congrArg f (spin_casimir k)
  simp only [map_sum, map_mul, map_smul, map_one] at h
  exact h

/-- Casimir pierwszej chiralności. -/
theorem square_plus (k : ℕ) :
    square (Jplus k) = ((k : ℂ) / 2 * ((k : ℂ) / 2 + 1)) • (1 : Op k) :=
  square_mapped_J k (leftAlg k)

/-- Casimir drugiej chiralności. -/
theorem square_minus (k : ℕ) :
    square (Jminus k) = ((k : ℂ) / 2 * ((k : ℂ) / 2 + 1)) • (1 : Op k) :=
  square_mapped_J k (rightAlg k)

/-- Równość dwóch chiralnych Casimirów. -/
theorem square_plus_eq_minus (k : ℕ) : square (Jplus k) = square (Jminus k) :=
  (square_plus k).trans (square_minus k).symm

/-- Ortogonalność jest równością operatorów, bez symetryzacji. -/
theorem L_dot_A (k : ℕ) : ∑ a, L k a * A k a = 0 := by
  calc
    _ = square (Jplus k) - square (Jminus k) := by
      rw [square, square, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold L A Jplus Jminus
      rw [add_mul, mul_sub, mul_sub, left_right_commute]
      abel
    _ = 0 := sub_eq_zero.mpr (square_plus_eq_minus k)

/-- Ortogonalność także po odwróceniu kolejności mnożenia. -/
theorem A_dot_L (k : ℕ) : ∑ a, A k a * L k a = 0 := by
  rw [← L_dot_A k]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold L A Jplus Jminus
  simp only [add_mul, sub_mul, mul_add, mul_sub, left_right_commute]
  abel

/-- Rozkład sumy kwadratów na obie części chiralne. -/
theorem square_L_add_square_A (k : ℕ) :
    square (L k) + square (A k) = (2 : ℂ) • (square (Jplus k) + square (Jminus k)) := by
  unfold square
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [L, A, add_mul, sub_mul, mul_add, mul_sub, two_smul]
  abel

/-- Casimir całej powłoki w jednostkach `ℏ = 1`, przy `n = k + 1`. -/
theorem casimir (k : ℕ) :
    square (L k) + square (A k) = (((k : ℂ) + 1)^2 - 1) • (1 : Op k) := by
  rw [square_L_add_square_A, square_plus, square_minus]
  module

/-! ## Działanie pełnej sumy prostej -/

/-- Homomorfizm algebr zespolonych zachowuje komutatory. -/
theorem map_commutator (k : ℕ) (f : Spin k →ₐ[ℂ] Op k) (X Y : Spin k) :
    f ⁅X, Y⁆ = ⁅f X, f Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

/-- Reprezentacja rzeczywistej algebry `su(2) ⊕ su(2)` na całej powłoce. -/
def pairLie (k : ℕ) : su2 × su2 →ₗ⁅ℝ⁆ Op k where
  toFun p := leftAlg k (spinLie k p.1) + rightAlg k (spinLie k p.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, leftAlg_apply,
      rightAlg_apply, smul_kronecker, kronecker_smul, smul_add]
  map_lie' := by
    intro x y
    have hr : ⁅rightAlg k (spinLie k x.2), leftAlg k (spinLie k y.1)⁆ = 0 := by
      rw [← lie_skew, lie_left_right, neg_zero]
    simp only [LieAlgebra.Prod.bracket_apply, LieHom.map_lie, map_commutator, add_lie,
      lie_add, lie_left_right, hr, add_zero, zero_add]

/-- Jawne działanie obu czynników na wspólnej przestrzeni. -/
theorem pairLie_apply (k : ℕ) (x y : su2) :
    pairLie k (x,y) = leftAlg k (spinLie k x) + rightAlg k (spinLie k y) := rfl

/-- Rzeczywiste generatory są antyhermitowskie i bezśladowe na całej powłoce. -/
theorem pairLie_skew_trace (k : ℕ) (p : su2 × su2) :
    (pairLie k p)ᴴ = -pairLie k p ∧ trace (pairLie k p) = 0 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, tx⟩ := spinLie_mem k x
  obtain ⟨hy, ty⟩ := spinLie_mem k y
  rw [pairLie_apply, leftAlg_apply, rightAlg_apply]
  constructor
  · rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      hx, hy, neg_add]
    ext p q
    simp only [Matrix.add_apply, Matrix.neg_apply, kroneckerMap_apply, neg_mul, mul_neg]
  · rw [trace_add, trace_kronecker, trace_kronecker, tx, ty, zero_mul, mul_zero, add_zero]

/-- Na pierwszym składniku otrzymujemy generatory `−i J₊`. -/
theorem pairLie_plus (k : ℕ) (a : Fin 3) :
    pairLie k (axis a, 0) = (-I) • Jplus k a := by
  rw [pairLie_apply, spinLie_axis, map_zero, map_zero, add_zero, map_smul, Jplus]

/-- Na drugim składniku otrzymujemy generatory `−i J₋`. -/
theorem pairLie_minus (k : ℕ) (a : Fin 3) :
    pairLie k (0, axis a) = (-I) • Jminus k a := by
  rw [pairLie_apply, spinLie_axis, map_zero, map_zero, zero_add, map_smul, Jminus]

/-- Generator obrotu należy do obrazu przekątnej. -/
theorem pairLie_L (k : ℕ) (a : Fin 3) :
    pairLie k (axis a, axis a) = (-I) • L k a := by
  rw [pairLie_apply, spinLie_axis, map_smul, map_smul, L, smul_add, Jplus, Jminus]

/-- Generator Rungego–Lenza odpowiada przeciwnym współrzędnym chiralnym. -/
theorem pairLie_A (k : ℕ) (a : Fin 3) :
    pairLie k (axis a, -axis a) = (-I) • A k a := by
  rw [pairLie_apply, map_neg, spinLie_axis, map_smul, map_neg, map_smul, A, smul_sub,
    Jplus, Jminus, sub_eq_add_neg]

/-- Ślad po drugim czynniku odtwarza pierwszy generator z czynnikiem wymiaru. -/
theorem pairLie_trace_second (k : ℕ) (X Y : su2) (i j : Fin (k+1)) :
    ∑ r, pairLie k (X,Y) (i,r) (j,r) = ((k : ℂ) + 1) * spinLie k X i j := by
  have ht : ∑ r, spinLie k Y r r = 0 := (spinLie_mem k Y).2
  simp only [pairLie_apply, leftAlg_apply, rightAlg_apply, Matrix.add_apply, kronecker_apply,
    Matrix.one_apply_eq, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, ht,
    mul_zero, add_zero]

/-- Ślad po pierwszym czynniku odtwarza drugi generator z czynnikiem wymiaru. -/
theorem pairLie_trace_first (k : ℕ) (X Y : su2) (i j : Fin (k+1)) :
    ∑ r, pairLie k (X,Y) (r,i) (r,j) = ((k : ℂ) + 1) * spinLie k Y i j := by
  have ht : ∑ r, spinLie k X r r = 0 := (spinLie_mem k X).2
  simp only [pairLie_apply, leftAlg_apply, rightAlg_apply, Matrix.add_apply, kronecker_apply,
    Matrix.one_apply_eq, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.sum_mul, ht,
    zero_mul, zero_add]

/-- Wierność działania obu kopii algebry dla `n ≥ 2`. -/
theorem pairLie_injective (k : ℕ) (hk : 0 < k) : Function.Injective (pairLie k) := by
  rintro ⟨X,Y⟩ ⟨X',Y'⟩ h
  have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  apply Prod.ext
  · apply spinLie_injective k hk
    ext i j
    apply mul_left_cancel₀ hn
    rw [← pairLie_trace_second k X Y, ← pairLie_trace_second k X' Y', h]
  · apply spinLie_injective k hk
    ext i j
    apply mul_left_cancel₀ hn
    rw [← pairLie_trace_first k X Y, ← pairLie_trace_first k X' Y', h]

/-- Pierwsza powłoka jest jednowymiarową reprezentacją trywialną. -/
theorem pairLie_ground (p : su2 × su2) : pairLie 0 p = 0 := by
  obtain ⟨X,Y⟩ := p
  rw [pairLie_apply, spinLie_ground, spinLie_ground, map_zero, map_zero, add_zero]

/-! ## Identyfikacja z iloczynem tensorowym w Mathlib -/

/-- Przestrzeń pojedynczego spinu. -/
abbrev V (k : ℕ) := Fin (k+1) → ℂ

/-- Baza złożona z tensorów prostych dwóch baz standardowych. -/
def tensorBasis (k : ℕ) : Module.Basis (Index k) ℂ (V k ⊗[ℂ] V k) :=
  (Pi.basisFun ℂ (Fin (k+1))).tensorProduct (Pi.basisFun ℂ (Fin (k+1)))

/-- Współrzędne w bazie tensorowej identyfikują iloczyn z przestrzenią powłoki. -/
def tensorCoords (k : ℕ) : (V k ⊗[ℂ] V k) ≃ₗ[ℂ] State k := (tensorBasis k).equivFun

/-- Działanie obu kopii `su(2)` na tensorze prostym. -/
theorem pairLie_tensor (k : ℕ) (X Y : su2) (u v : V k) :
    Matrix.toLin (tensorBasis k) (tensorBasis k) (pairLie k (X,Y)) (u ⊗ₜ[ℂ] v) =
      ((spinLie k X *ᵥ u) ⊗ₜ[ℂ] v) + (u ⊗ₜ[ℂ] (spinLie k Y *ᵥ v)) := by
  rw [pairLie_apply, leftAlg_apply, rightAlg_apply, map_add, LinearMap.add_apply]
  unfold tensorBasis
  rw [Matrix.toLin_kronecker, Matrix.toLin_kronecker, Matrix.toLin_one,
    Matrix.toLin_eq_toLin', TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.id_apply, Matrix.toLin'_apply, Matrix.toLin'_apply]

/-- Współrzędne równania działania wprost dla macierzowego `mulVec`. -/
theorem pairLie_mulVec_tensor (k : ℕ) (X Y : su2) (u v : V k) :
    pairLie k (X,Y) *ᵥ tensorCoords k (u ⊗ₜ[ℂ] v) =
      tensorCoords k (((spinLie k X *ᵥ u) ⊗ₜ[ℂ] v) + (u ⊗ₜ[ℂ] (spinLie k Y *ᵥ v))) := by
  rw [← pairLie_tensor]
  exact (Matrix.repr_toLin (tensorBasis k) (tensorBasis k) _ _).symm

/-! ## Nieprzywiedlność względem obu chiralności łącznie -/

/-- Obie chiralności generują wszystkie jednostki macierzowe iloczynu tensorowego. -/
theorem chiral_generates (k : ℕ) (S : Subalgebra ℂ (Op k))
    (hp : ∀ a, Jplus k a ∈ S) (hm : ∀ a, Jminus k a ∈ S) : S = ⊤ := by
  apply full_of_units
  rintro ⟨i, r⟩ ⟨j, s⟩
  have hx : leftAlg k (Matrix.single i j (1 : ℂ)) ∈ S :=
    spin_units_mem k (S.comap (leftAlg k)) (hp 0) (hp 2) i j
  have hy : rightAlg k (Matrix.single r s (1 : ℂ)) ∈ S :=
    spin_units_mem k (S.comap (rightAlg k)) (hm 0) (hm 2) r s
  simpa only [left_mul_right, single_kronecker_single, one_mul] using S.mul_mem hx hy

/-- `L` i `A` generują pełną zespoloną algebrę operatorów na powłoce. -/
theorem shell_generates (k : ℕ) (S : Subalgebra ℂ (Op k))
    (hL : ∀ a, L k a ∈ S) (hA : ∀ a, A k a ∈ S) : S = ⊤ := by
  apply chiral_generates
  · intro a
    rw [Jplus_eq]
    exact S.smul_mem (S.add_mem (hL a) (hA a)) _
  · intro a
    rw [Jminus_eq]
    exact S.smul_mem (S.sub_mem (hL a) (hA a)) _

/-- Żadna właściwa niezerowa podprzestrzeń zespolona nie jest niezmiennicza
jednocześnie względem `L` i `A`. -/
theorem irreducible (k : ℕ) (W : Submodule ℂ (State k))
    (hL : ∀ a v, v ∈ W → L k a *ᵥ v ∈ W)
    (hA : ∀ a v, v ∈ W → A k a *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  trivial_of_preserving_top W (shell_generates k (preserving W) hL hA)

/-- Nieprzywiedlność bezpośrednio dla homomorfizmu sumy prostej algebr Liego. -/
theorem pairLie_irreducible (k : ℕ) (W : Submodule ℂ (State k))
    (h : ∀ p v, v ∈ W → pairLie k p *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  apply irreducible k W
  · intro a v hv
    have hh := W.smul_mem I (h (axis a, axis a) v hv)
    rwa [pairLie_L, Matrix.smul_mulVec, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul] at hh
  · intro a v hv
    have hh := W.smul_mem I (h (axis a, -axis a) v hv)
    rwa [pairLie_A, Matrix.smul_mulVec, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul] at hh

/-! ## Rozkład charakteru na torusie diagonalnym -/

/-- Etykiety całkowitych spinów `0 ≤ ℓ ≤ k` i ich kolejnych wag `ℓ − r`. -/
abbrev Orbitals (k : ℕ) := Σ ℓ : Fin (k+1), Fin (2*ℓ.val+1)

/-- Waga operatora `Lz` w bazie iloczynu tensorowego. -/
def totalWeight (k : ℕ) (p : Index k) : ℂ := weight k p.1 + weight k p.2

/-- Operator diagonalny w wybranej bazie. -/
theorem Lz_diagonal (k : ℕ) : L k 2 = diagonal (totalWeight k) := by
  change leftAlg k (Jz k) + rightAlg k (Jz k) = _
  rw [leftAlg_apply, rightAlg_apply, Jz, ← diagonal_one, diagonal_kronecker_diagonal,
    diagonal_kronecker_diagonal, diagonal_add]
  simp only [one_mul, mul_one]
  rfl

/-- Podział kwadratu indeksów na brzegi mniejszych kwadratów. Na brzegu
o numerze `ℓ` jest `2ℓ+1` wag. To bijekcja etykiet wagowych, nie zmiana
bazy diagonalizująca kwadrat momentu pędu. -/
def orbitalEquiv (k : ℕ) : Index k ≃ Orbitals k where
  toFun p :=
    let x := k - p.1.val
    let y := p.2.val
    let l := max x y
    ⟨⟨l, by dsimp [l, x, y]; omega⟩, ⟨l + y - x, by dsimp [l, x, y]; omega⟩⟩
  invFun q :=
    let l := q.1.val
    let r := q.2.val
    (⟨k - min l (2*l-r), by omega⟩, ⟨min l r, by dsimp [l, r]; omega⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  right_inv q := by
    apply Sigma.ext
    · apply Fin.ext
      dsimp only
      omega
    · apply (Fin.heq_ext_iff (by dsimp only; omega)).mpr
      dsimp only
      omega

/-- Bijekcja zachowuje wartość `Lz`, z uwzględnieniem obu końców każdego pasma. -/
theorem orbitalEquiv_weight (k : ℕ) (p : Index k) :
    totalWeight k p =
      weight (2 * (orbitalEquiv k p).1.val) (orbitalEquiv k p).2 := by
  have he : k + (orbitalEquiv k p).2.val =
      (orbitalEquiv k p).1.val + p.1.val + p.2.val := by
    dsimp only [orbitalEquiv, Equiv.coe_fn_mk]
    omega
  have hc := congrArg (fun r : ℕ => (r : ℂ)) he
  unfold totalWeight weight
  push_cast at hc ⊢
  linear_combination hc

/-- Równość sum dla dowolnej funkcji wag, z zachowaniem ich krotności. -/
theorem diagonal_weights (k : ℕ) {M : Type} [AddCommMonoid M] (f : ℂ → M) :
    ∑ p, f (totalWeight k p) =
      ∑ ℓ : Fin (k+1), ∑ r : Fin (2*ℓ.val+1), f (weight (2*ℓ.val) r) := by
  let g : Orbitals k → M := fun q => f (weight (2*q.1.val) q.2)
  calc
    _ = ∑ q, g q := Fintype.sum_equiv (orbitalEquiv k) _ g
      (fun p => congrArg f (orbitalEquiv_weight k p))
    _ = _ := Fintype.sum_sigma g

/-- Liczba wag po rozkładzie diagonalnym zgadza się z wymiarem całej powłoki. -/
theorem orbital_count (k : ℕ) :
    ∑ ℓ : Fin (k+1), (2 * ℓ.val + 1) = (k+1)^2 := by
  have h := Fintype.card_congr (orbitalEquiv k)
  rw [index_card] at h
  simpa only [Orbitals, Fintype.card_sigma, Fintype.card_fin] using h.symm

/-- Ślad macierzowej funkcji wykładniczej na macierzy diagonalnej.
Parametr `t` może być zespolony. -/
theorem trace_exp_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℂ) (d : ι → ℂ) :
    trace (NormedSpace.exp (t • diagonal d)) = ∑ i, NormedSpace.exp (t * d i) := by
  rw [← diagonal_smul, Matrix.exp_diagonal, trace_diagonal]
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul]

/-- Rozkład charakteru restrykcji do torusa diagonalnego. Dla `t = −i θ`
są to ślady obrotów wokół osi z. Każdy spin `ℓ = 0,…,k` występuje w sumie raz. -/
theorem diagonal_character (k : ℕ) (t : ℂ) :
    trace (NormedSpace.exp (t • L k 2)) =
      ∑ ℓ : Fin (k+1), trace (NormedSpace.exp (t • Jz (2*ℓ.val))) := by
  rw [Lz_diagonal, trace_exp_diagonal]
  simp only [Jz, trace_exp_diagonal]
  exact diagonal_weights k (fun x => NormedSpace.exp (t * x))

/-! ## Przestrzenie wagowe i najwyższe wagi działania diagonalnego -/

/-- Przestrzeń własna macierzy diagonalnej jest przestrzenią współrzędnych
o ustalonej wartości na przekątnej. -/
def diagonalEigenCoords {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (z : ℂ) :
    Module.End.eigenspace (Matrix.toLin' (diagonal d)) z ≃ₗ[ℂ] ({i // d i = z} → ℂ) := by
  classical
  refine
    { toFun := fun v i => v.val i.val
      invFun := fun w => ⟨fun i => if h : d i = z then w ⟨i,h⟩ else 0, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    funext i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : d i = z <;> simp [hi]
  · intro v
    apply Subtype.ext
    funext i
    dsimp only
    by_cases hi : d i = z
    · simp [hi]
    · rw [dite_eq_right hi]
      have hv := Module.End.mem_eigenspace_iff.mp v.property
      have hh := congrFun hv i
      rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hh
      have he : (d i - z) * v.val i = 0 := by rw [sub_mul, hh, sub_self]
      exact ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hi)).symm
  · intro w
    funext i
    simp [i.property]

/-- Warunek na dwa indeksy w przestrzeni nieujemnej wagi `m`. -/
theorem totalWeight_eq_nat (k m : ℕ) (p : Index k) :
    totalWeight k p = (m : ℂ) ↔ p.1.val + p.2.val + m = k := by
  unfold totalWeight weight
  constructor
  · intro h
    apply Nat.cast_injective (R := ℂ)
    push_cast
    linear_combination -h
  · intro h
    have hc := congrArg (fun r : ℕ => (r : ℂ)) h
    push_cast at hc
    linear_combination -hc

/-- Dla nieujemnej wagi `m` wystarczy pierwszy indeks z zakresu 0,…,k−m. -/
def weightFiber (k m : ℕ) :
    {p : Index k // totalWeight k p = (m : ℂ)} ≃ Fin (k+1-m) where
  toFun p := ⟨p.val.1.val, by
    have h := (totalWeight_eq_nat k m p.val).mp p.property
    omega⟩
  invFun i := ⟨(⟨i.val, by omega⟩, ⟨k - m - i.val, by omega⟩), by
    rw [totalWeight_eq_nat]
    dsimp only
    omega⟩
  left_inv p := by
    have h := (totalWeight_eq_nat k m p.val).mp p.property
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      dsimp only
      omega
  right_inv _ := rfl

/-- Dokładny wymiar przestrzeni własnej `Lz` przy każdej nieujemnej wadze,
także dla `m > k`, gdy wymiar jest zerowy. -/
theorem Lz_eigenspace_finrank (k m : ℕ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (L k 2)) (m : ℂ)) = k+1-m := by
  classical
  rw [Lz_diagonal, (diagonalEigenCoords (totalWeight k) m).finrank_eq, Module.finrank_pi,
    Fintype.card_congr (weightFiber k m), Fintype.card_fin]

/-- Zespolona akcja diagonalna. Wkłady obu czynników komutują. -/
def diagonalLie (k : ℕ) : Spin k →ₗ⁅ℂ⁆ Op k where
  toFun X := leftAlg k X + rightAlg k X
  map_add' x y := by
    simp only [map_add]
    abel
  map_smul' c x := by simp only [map_smul, RingHom.id_apply, smul_add]
  map_lie' := by
    intro x y
    have hr : ⁅rightAlg k x, leftAlg k y⁆ = 0 := by
      rw [← lie_skew, lie_left_right, neg_zero]
    simp only [map_commutator, add_lie, lie_add, lie_left_right, hr, add_zero, zero_add]

/-- Drabinka podnosząca całkowitą wagę o jeden. -/
def orbitalUp (k : ℕ) : Op k := diagonalLie k (raising k)

/-- Drabinka obniżająca całkowitą wagę o jeden. -/
def orbitalDown (k : ℕ) : Op k := diagonalLie k (lowering k)

/-- Drabinki diagonalne są wzajemnie sprzężone. -/
theorem orbitalDown_adjoint (k : ℕ) : (orbitalDown k)ᴴ = orbitalUp k := by
  change (leftAlg k (lowering k) + rightAlg k (lowering k))ᴴ =
    leftAlg k (raising k) + rightAlg k (raising k)
  simp only [lowering, leftAlg_apply, rightAlg_apply, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose]

/-- Komutator z operatorem podnoszenia wagi całkowitej. -/
theorem lie_Lz_up (k : ℕ) : ⁅L k 2, orbitalUp k⁆ = orbitalUp k := by
  change ⁅diagonalLie k (Jz k), diagonalLie k (raising k)⁆ = _
  rw [← LieHom.map_lie, lie_Jz_raising]
  rfl

/-- Komutator z operatorem obniżania wagi całkowitej. -/
theorem lie_Lz_down (k : ℕ) : ⁅L k 2, orbitalDown k⁆ = -orbitalDown k := by
  change ⁅diagonalLie k (Jz k), diagonalLie k (lowering k)⁆ = _
  rw [← LieHom.map_lie, lie_Jz_lowering, map_neg]
  rfl

/-- Komutator drabinek całkowitego momentu pędu. -/
theorem lie_up_down (k : ℕ) : ⁅orbitalUp k, orbitalDown k⁆ = (2 : ℂ) • L k 2 := by
  rw [orbitalUp, orbitalDown, ← LieHom.map_lie, lie_raising_lowering, map_smul]
  rfl

/-- Podnoszenie przenosi wektory wagi `m` do przestrzeni wagi `m+1`. -/
theorem orbitalUp_maps (k m : ℕ) (v : State k)
    (hv : v ∈ Module.End.eigenspace (Matrix.toLin' (L k 2)) (m : ℂ)) :
    Matrix.toLin' (orbitalUp k) v ∈
      Module.End.eigenspace (Matrix.toLin' (L k 2)) ((m+1 : ℕ) : ℂ) := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
  have hc := congrArg (fun X : Op k => X *ᵥ v) (lie_Lz_up k)
  rw [Ring.lie_def, Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_smul] at hc
  rw [Matrix.toLin'_apply, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)

/-- Istnienie niezerowego stanu najwyższej wagi `ℓ` wynika ze spadku
wymiaru przestrzeni wagowej o jeden. -/
theorem exists_highest (k : ℕ) (ℓ : Fin (k+1)) :
    ∃ v : State k, v ≠ 0 ∧ L k 2 *ᵥ v = (ℓ.val : ℂ) • v ∧ orbitalUp k *ᵥ v = 0 := by
  let f := (Matrix.toLin' (orbitalUp k)).restrict (orbitalUp_maps k ℓ.val)
  have hn : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Lz_eigenspace_finrank, Lz_eigenspace_finrank]
    omega
  obtain ⟨v, hv, hne⟩ := (LinearMap.ker f).ne_bot_iff.mp hn
  refine ⟨v.val, fun h => hne (Subtype.ext h), Module.End.mem_eigenspace_iff.mp v.property, ?_⟩
  exact congrArg Subtype.val (LinearMap.mem_ker.mp hv)

/-! ## Drabinki w sektorach całkowitego momentu pędu -/

/-- Pierwsza składowa działania diagonalnego wyrażona przez drabinki. -/
theorem Lx_ladders (k : ℕ) :
    L k 0 = (1/2 : ℂ) • (orbitalUp k + orbitalDown k) := by
  change diagonalLie k (Jx k) = _
  rw [Jx, map_smul, map_add]
  rfl

/-- Druga składowa działania diagonalnego wyrażona przez drabinki. -/
theorem Ly_ladders (k : ℕ) :
    L k 1 = (-I/2) • (orbitalUp k - orbitalDown k) := by
  change diagonalLie k (Jy k) = _
  rw [Jy, map_smul, map_sub]
  rfl

/-- Postać operatora kwadratu momentu pędu przydatna do odczytu jego widma. -/
theorem square_L_ladders (k : ℕ) :
    square (L k) = orbitalUp k * orbitalDown k + L k 2 * L k 2 - L k 2 := by
  have h := lie_up_down k
  rw [Ring.lie_def] at h
  have hc : orbitalDown k * orbitalUp k = orbitalUp k * orbitalDown k - (2 : ℂ) • L k 2 :=
    by rw [← h, sub_sub_cancel]
  rw [square, Fin.sum_univ_three, Lx_ladders, Ly_ladders, transverse_identity, hc]
  module

/-- Wektor najwyższej wagi można unormować względem standardowego iloczynu hermitowskiego. -/
theorem exists_unit_highest (k : ℕ) (ℓ : Fin (k+1)) :
    ∃ v : State k, (v ≠ 0 ∧ L k 2 *ᵥ v = (ℓ.val : ℂ) • v ∧ orbitalUp k *ᵥ v = 0) ∧
      star v ⬝ᵥ v = 1 := by
  obtain ⟨v, hn, hz, hu⟩ := exists_highest k ℓ
  open scoped ComplexOrder in
    have hp := dotProduct_star_self_pos_iff.mpr hn
    have hr := (Complex.pos_iff.mp hp).1
    let d := (Real.sqrt (star v ⬝ᵥ v).re : ℂ)
    have hd : d * d = star v ⬝ᵥ v := by
      unfold d
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hr.le]
      exact (Complex.eq_re_of_ofReal_le hp.le).symm
    have hd0 : d ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
    have hstar : star (d⁻¹) = d⁻¹ := by simp [d]
    refine ⟨d⁻¹ • v, ⟨smul_ne_zero (inv_ne_zero hd0) hn, ?_, ?_⟩, ?_⟩
    · rw [Matrix.mulVec_smul, hz, smul_comm]
    · rw [Matrix.mulVec_smul, hu, smul_zero]
    · rw [star_smul, smul_dotProduct, dotProduct_smul, hstar, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, hd, inv_mul_cancel₀ hp.ne']

/-- Wektor najwyższej wagi `ℓ`, wybrany z udowodnionej niepustej rodziny. -/
def highest (k : ℕ) (ℓ : Fin (k+1)) : State k := (exists_unit_highest k ℓ).choose

/-- Charakterystyka wybranego wektora najwyższej wagi. -/
theorem highest_spec (k : ℕ) (ℓ : Fin (k+1)) :
    highest k ℓ ≠ 0 ∧ L k 2 *ᵥ highest k ℓ = (ℓ.val : ℂ) • highest k ℓ ∧
      orbitalUp k *ᵥ highest k ℓ = 0 :=
  (exists_unit_highest k ℓ).choose_spec.1

/-- Norma hermitowska wybranego stanu najwyższego wynosi jeden. -/
theorem highest_unit (k : ℕ) (ℓ : Fin (k+1)) :
    star (highest k ℓ) ⬝ᵥ highest k ℓ = 1 :=
  (exists_unit_highest k ℓ).choose_spec.2

/-- Kolejne obniżenia stanu najwyższego, przed normalizacją względną. -/
def chain (k : ℕ) (ℓ : Fin (k+1)) : ℕ → State k
  | 0 => highest k ℓ
  | r+1 => orbitalDown k *ᵥ chain k ℓ r

/-- Waga po `r` obniżeniach. -/
theorem chain_Lz (k : ℕ) (ℓ : Fin (k+1)) (r : ℕ) :
    L k 2 *ᵥ chain k ℓ r = ((ℓ.val : ℂ) - r) • chain k ℓ r := by
  induction r with
  | zero =>
    rw [chain, Nat.cast_zero, sub_zero]
    exact (highest_spec k ℓ).2.1
  | succ r ih =>
    have h := congrArg (fun X : Op k => X *ᵥ chain k ℓ r) (lie_Lz_down k)
    rw [Ring.lie_def, Matrix.sub_mulVec, Matrix.neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      ih, mulVec_smul] at h
    rw [chain, sub_eq_iff_eq_add.mp h, Nat.cast_add, Nat.cast_one]
    module

/-- Podniesienie cofa jeden krok z jawnym współczynnikiem. -/
theorem chain_up (k : ℕ) (ℓ : Fin (k+1)) (r : ℕ) :
    orbitalUp k *ᵥ chain k ℓ (r+1) =
      (((r : ℂ) + 1) * (2 * (ℓ.val : ℂ) - r)) • chain k ℓ r := by
  have step (s : ℕ) :
      orbitalUp k *ᵥ chain k ℓ (s+1) =
        (2 : ℂ) • (((ℓ.val : ℂ) - s) • chain k ℓ s) +
        orbitalDown k *ᵥ (orbitalUp k *ᵥ chain k ℓ s) := by
    have h := congrArg (fun X : Op k => X *ᵥ chain k ℓ s) (lie_up_down k)
    rw [Ring.lie_def, Matrix.sub_mulVec, Matrix.smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      chain_Lz] at h
    exact sub_eq_iff_eq_add.mp h
  induction r with
  | zero =>
    rw [step, chain, (highest_spec k ℓ).2.2, mulVec_zero, Nat.cast_zero]
    module
  | succ r ih =>
    rw [step (r+1), ih, Matrix.mulVec_smul, chain, Nat.cast_add, Nat.cast_one]
    module

/-- Żaden ze stanów dla r = 0,…,2ℓ nie znika. -/
theorem chain_ne_zero (k : ℕ) (ℓ : Fin (k+1)) (r : ℕ) (hr : r ≤ 2*ℓ.val) :
    chain k ℓ r ≠ 0 := by
  induction r with
  | zero => exact (highest_spec k ℓ).1
  | succ r ih =>
    have hc : ((r : ℂ) + 1) * (2 * (ℓ.val : ℂ) - r) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast (show r + 1 ≠ 0 by omega)
      · apply sub_ne_zero.mpr
        exact_mod_cast (show 2 * ℓ.val ≠ r by omega)
    intro h
    have he := chain_up k ℓ r
    rw [h, Matrix.mulVec_zero] at he
    exact smul_ne_zero hc (ih (by omega)) he.symm

/-- Na końcu łańcucha obniżanie daje zero. Używamy sprzężenia hermitowskiego. -/
theorem chain_end (k : ℕ) (ℓ : Fin (k+1)) : chain k ℓ (2*ℓ.val+1) = 0 := by
  open scoped ComplexOrder in
    have h := chain_up k ℓ (2*ℓ.val)
    push_cast at h
    rw [sub_self, mul_zero, zero_smul] at h
    rw [chain]
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp
    rw [orbitalDown_adjoint, ← mulVec_mulVec]
    exact h

/-- Każdy stan z łańcucha ma ten sam Casimir orbitalny. -/
theorem chain_square_L (k : ℕ) (ℓ : Fin (k+1)) (r : ℕ) :
    square (L k) *ᵥ chain k ℓ r = ((ℓ.val : ℂ) * (ℓ.val + 1 : ℂ)) • chain k ℓ r := by
  have hu : orbitalUp k *ᵥ (orbitalDown k *ᵥ chain k ℓ r) =
      (((r : ℂ) + 1) * (2 * (ℓ.val : ℂ) - r)) • chain k ℓ r := chain_up k ℓ r
  rw [square_L_ladders, Matrix.sub_mulVec, Matrix.add_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, hu, chain_Lz, Matrix.mulVec_smul, chain_Lz]
  module

/-! ## Wspólna baza własna L² i Lz -/

/-- Skala ustalająca współczynniki drabinek wewnątrz jednego multipletu.
Faza całego multipletu zależy od wyboru jednostkowego stanu najwyższego. -/
def chainScale (n : ℕ) (r : Fin (n+1)) : ℂ :=
  Fin.induction (motive := fun _ => ℂ) 1 (fun i c => c / rung n i.castSucc) r

/-- Przejście do sąsiedniego indeksu zmienia skalę o dokładny czynnik drabinki. -/
theorem chainScale_succ (n : ℕ) (i : Fin n) :
    chainScale n i.succ * rung n i.castSucc = chainScale n i.castSucc := by
  change chainScale n i.castSucc / rung n i.castSucc * rung n i.castSucc = _
  exact div_mul_cancel₀ _ (rung_ne_zero n i.castSucc i.isLt)

/-- Skala nigdy nie zeruje żadnego wektora w multiplecie. -/
theorem chainScale_ne_zero (n : ℕ) (r : Fin (n+1)) : chainScale n r ≠ 0 := by
  induction r using Fin.induction with
  | zero => exact one_ne_zero
  | succ i ih => exact div_ne_zero ih (rung_ne_zero n i.castSucc i.isLt)

/-- Stan orbitalny określony przez spin `ℓ` oraz pozycję `r` w jego łańcuchu. -/
def angularState (k : ℕ) (q : Orbitals k) : State k :=
  chainScale (2*q.1.val) q.2 • chain k q.1 q.2.val

/-- Każdy stan orbitalny jest niezerowy. -/
theorem angularState_ne_zero (k : ℕ) (q : Orbitals k) : angularState k q ≠ 0 :=
  smul_ne_zero (chainScale_ne_zero _ _) (chain_ne_zero k q.1 q.2.val (Nat.lt_succ_iff.mp q.2.isLt))

/-- Wartość własna składowej osiowej w stanie orbitalnym. -/
theorem angularState_Lz (k : ℕ) (q : Orbitals k) :
    L k 2 *ᵥ angularState k q = ((q.1.val : ℂ) - q.2.val) • angularState k q := by
  rw [angularState, Matrix.mulVec_smul, chain_Lz, smul_comm]

/-- Wartość własna kwadratu całkowitego momentu pędu. -/
theorem angularState_square_L (k : ℕ) (q : Orbitals k) :
    square (L k) *ᵥ angularState k q =
      ((q.1.val : ℂ) * (q.1.val + 1 : ℂ)) • angularState k q := by
  rw [angularState, Matrix.mulVec_smul, chain_square_L, smul_comm]

/-- Zespolona etykieta dwóch rzeczywistych wartości własnych służy wyłącznie
do dowodu liniowej niezależności wspólnych wektorów własnych. -/
def jointLabel (k : ℕ) (q : Orbitals k) : ℂ :=
  ((q.1.val : ℂ) * (q.1.val + 1 : ℂ)) + I * ((q.1.val : ℂ) - q.2.val)

/-- Funkcja `ℓ ↦ ℓ(ℓ+1)` rozróżnia nieujemne spiny orbitalne. -/
theorem angularValue_injective :
    Function.Injective (fun n : ℕ => (n : ℂ) * (n + 1 : ℂ)) := by
  intro i j h
  change (i : ℂ) * (i + 1 : ℂ) = (j : ℂ) * (j + 1 : ℂ) at h
  have hn : i * (i+1) = j * (j+1) := by exact_mod_cast h
  rcases lt_trichotomy i j with hij | hij | hij
  · have hh : i * (i+1) < j * (j+1) := by nlinarith
    exact (hh.ne hn).elim
  · exact hij
  · have hh : j * (j+1) < i * (i+1) := by nlinarith
    exact (hh.ne hn.symm).elim

/-- Rozmaite pary indeksów mają różne wspólne wartości własne. -/
theorem jointLabel_injective (k : ℕ) : Function.Injective (jointLabel k) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [jointLabel] at hr hi
  have hij : i = j := by
    apply Fin.ext
    apply angularValue_injective
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
    push_cast at hc
    exact hc
  subst j
  have hrs : r = s := by
    apply Fin.ext
    apply Nat.cast_injective (R := ℝ)
    rw [← sub_sub_cancel (i.val : ℝ) (r.val : ℝ), hi, sub_sub_cancel]
  subst s
  rfl

/-- Niezależność wszystkich stanów wynika z jednoczesnego rozróżniania ich
przez `L²` i `Lz`. -/
theorem angularState_independent (k : ℕ) :
    LinearIndependent ℂ (angularState k) := by
  apply Module.End.eigenvectors_linearIndependent'
    (Matrix.toLin' (square (L k) + I • L k 2)) _ (jointLabel_injective k)
  intro q
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, angularState_ne_zero k q⟩
  rw [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec, angularState_square_L,
    angularState_Lz, jointLabel, add_smul, smul_smul]

/-- Wspólna baza własna `L²` i `Lz` obejmująca wszystkie stany powłoki. -/
def angularBasis (k : ℕ) : Module.Basis (Orbitals k) ℂ (State k) :=
  basisOfLinearIndependentOfCardEqFinrank' (angularState k) (angularState_independent k)
    (by rw [← Fintype.card_congr (orbitalEquiv k), index_card, state_finrank])

/-- Elementy skonstruowanej bazy to wybrane stany orbitalne. -/
theorem angularBasis_apply (k : ℕ) (q : Orbitals k) : angularBasis k q = angularState k q := by
  rw [angularBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Wspólna diagonalizacja dwóch obserwabli z dokładnymi wartościami własnymi. -/
theorem joint_spectrum (k : ℕ) (q : Orbitals k) :
    square (L k) *ᵥ angularBasis k q =
        ((q.1.val : ℂ) * (q.1.val + 1 : ℂ)) • angularBasis k q ∧
    L k 2 *ᵥ angularBasis k q = ((q.1.val : ℂ) - q.2.val) • angularBasis k q := by
  rw [angularBasis_apply]
  exact ⟨angularState_square_L k q, angularState_Lz k q⟩

/-! ## Krotności operatora L² -/

/-- Macierz operatora w bazie jego wektorów własnych. -/
theorem matrix_in_eigenbasis {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (b : Module.Basis ι ℂ (State k)) (X : Op k) (d : ι → ℂ)
    (h : ∀ i, X *ᵥ b i = d i • b i) :
    LinearMap.toMatrix b b (Matrix.toLin' X) = diagonal d := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, h, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self_apply, diagonal_apply]
  by_cases e : i = j
  · subst j
    simp
  · simp [e, Ne.symm e]

/-- Cała macierz kwadratu momentu pędu po przejściu do bazy orbitalnej. -/
theorem square_L_diagonal (k : ℕ) :
    LinearMap.toMatrix (angularBasis k) (angularBasis k) (Matrix.toLin' (square (L k))) =
      diagonal (fun q : Orbitals k => (q.1.val : ℂ) * (q.1.val + 1 : ℂ)) :=
  matrix_in_eigenbasis k _ _ _ (fun q => (joint_spectrum k q).1)

/-- Pełna lista wartości własnych kwadratu momentu pędu. -/
theorem square_L_spectrum (k : ℕ) (z : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (square (L k))) z ↔
      ∃ ℓ : Fin (k+1), (ℓ.val : ℂ) * (ℓ.val + 1 : ℂ) = z := by
  have he : Matrix.toLin' (square (L k)) =
      Matrix.toLin (angularBasis k) (angularBasis k)
        (diagonal fun q : Orbitals k => (q.1.val : ℂ) * (q.1.val + 1 : ℂ)) := by
    rw [← square_L_diagonal, Matrix.toLin_toMatrix]
  rw [he, hasEigenvalue_toLin_diagonal_iff]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q.1,hq⟩
  · rintro ⟨ℓ,hℓ⟩
    exact ⟨⟨ℓ,0⟩,hℓ⟩

/-- Wymiar przestrzeni własnej to liczba wskazanych pozycji diagonalnych
w dowolnej bazie wektorów własnych. -/
theorem eigenspace_finrank_of_basis {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (b : Module.Basis ι ℂ (State k)) (X : Op k) (d : ι → ℂ)
    (h : LinearMap.toMatrix b b (Matrix.toLin' X) = diagonal d) (z : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' X) z) =
      Fintype.card {i // d i = z} := by
  let E := Module.End.eigenspace (Matrix.toLin' (diagonal d)) z
  have he : Module.End.eigenspace (Matrix.toLin' X) z =
      E.comap b.equivFun.toLinearMap := by
    ext v
    rw [Submodule.mem_comap]
    unfold E
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
    have hv := LinearMap.toMatrix_mulVec_repr b b (Matrix.toLin' X) v
    rw [h] at hv
    change Matrix.toLin' X v = z • v ↔ diagonal d *ᵥ b.equivFun v = z • b.equivFun v
    have hh : diagonal d *ᵥ b.equivFun v = b.equivFun (Matrix.toLin' X v) := hv
    rw [hh, ← map_smul, b.equivFun.injective.eq_iff]
  rw [he, (LinearEquiv.ofSubmodule' b.equivFun E).finrank_eq]
  exact (diagonalEigenCoords d z).finrank_eq.trans (Module.finrank_pi ℂ)

/-- Ustalone `ℓ(ℓ+1)` wybiera dokładnie jeden multiplet z bazy kątowej. -/
def angularFiber (k : ℕ) (ℓ : Fin (k+1)) :
    {q : Orbitals k // (q.1.val : ℂ) * (q.1.val + 1 : ℂ) = (ℓ.val : ℂ) * (ℓ.val + 1 : ℂ)} ≃
      Fin (2*ℓ.val+1) where
  toFun q := ⟨q.val.2.val, by
    have e : q.val.1.val = ℓ.val := angularValue_injective q.property
    have h := q.val.2.isLt
    omega⟩
  invFun r := ⟨⟨ℓ,r⟩, rfl⟩
  left_inv q := by
    have e : q.val.1.val = ℓ.val := angularValue_injective q.property
    apply Subtype.ext
    apply Sigma.ext (Fin.ext e.symm)
    exact (Fin.heq_ext_iff (by dsimp only; rw [e])).mpr rfl
  right_inv _ := rfl

/-- Krotność geometryczna `ℓ(ℓ+1)` jest dokładnie `2ℓ+1`. -/
theorem square_L_eigenspace_finrank (k : ℕ) (ℓ : Fin (k+1)) :
    Module.finrank ℂ
      (Module.End.eigenspace (Matrix.toLin' (square (L k))) ((ℓ.val : ℂ) * (ℓ.val + 1 : ℂ))) =
        2*ℓ.val+1 := by
  rw [eigenspace_finrank_of_basis k (angularBasis k) _ _ (square_L_diagonal k),
    Fintype.card_congr (angularFiber k ℓ), Fintype.card_fin]

/-! ## Bloki Clebscha–Gordana dla całej trójki obrotów -/

/-- Na szczycie każdego multipletu podnoszenie daje zero. -/
theorem angularBasis_up_zero (k : ℕ) (ℓ : Fin (k+1)) :
    orbitalUp k *ᵥ angularBasis k ⟨ℓ,0⟩ = 0 := by
  rw [angularBasis_apply, angularState, Matrix.mulVec_smul]
  change chainScale (2*ℓ.val) 0 • (orbitalUp k *ᵥ highest k ℓ) = 0
  rw [(highest_spec k ℓ).2.2, smul_zero]

/-- Podnoszenie ma dokładnie współczynnik macierzy spinu `ℓ`. -/
theorem angularBasis_up_succ (k : ℕ) (ℓ : Fin (k+1)) (r : Fin (2*ℓ.val)) :
    orbitalUp k *ᵥ angularBasis k ⟨ℓ,r.succ⟩ =
      rung (2*ℓ.val) r.castSucc • angularBasis k ⟨ℓ,r.castSucc⟩ := by
  have hr := rung_mul (2*ℓ.val) r.castSucc
  simp only [Fin.val_castSucc, Nat.cast_mul, Nat.cast_ofNat] at hr
  rw [angularBasis_apply, angularBasis_apply, angularState, angularState, Matrix.mulVec_smul]
  dsimp only [Fin.val_succ, Fin.val_castSucc]
  rw [chain_up, ← hr, smul_smul, smul_smul, ← mul_assoc, chainScale_succ, mul_comm]

/-- Na dole każdego multipletu obniżanie daje zero. -/
theorem angularBasis_down_last (k : ℕ) (ℓ : Fin (k+1)) :
    orbitalDown k *ᵥ angularBasis k ⟨ℓ,Fin.last (2*ℓ.val)⟩ = 0 := by
  rw [angularBasis_apply, angularState, Matrix.mulVec_smul]
  change chainScale (2*ℓ.val) (Fin.last (2*ℓ.val)) • chain k ℓ (2*ℓ.val+1) = 0
  rw [chain_end, smul_zero]

/-- Obniżanie ma ten sam rzeczywisty współczynnik co przeciwne przejście. -/
theorem angularBasis_down_castSucc (k : ℕ) (ℓ : Fin (k+1)) (r : Fin (2*ℓ.val)) :
    orbitalDown k *ᵥ angularBasis k ⟨ℓ,r.castSucc⟩ =
      rung (2*ℓ.val) r.castSucc • angularBasis k ⟨ℓ,r.succ⟩ := by
  rw [angularBasis_apply, angularBasis_apply, angularState, angularState, Matrix.mulVec_smul]
  dsimp only [Fin.val_succ, Fin.val_castSucc]
  rw [chain, smul_smul, mul_comm (rung _ _), chainScale_succ]

/-- W danym multiplecie indeks pozycji wyznacza stan jednoznacznie. -/
theorem orbital_mk_injective (k : ℕ) (ℓ : Fin (k+1)) :
    Function.Injective (fun i => (⟨ℓ,i⟩ : Orbitals k)) := by
  intro i j h
  exact eq_of_heq (Sigma.ext_iff.mp h).2

/-- Macierz operatora podnoszącego w bazie orbitalnej jest sumą prostą
macierzy podnoszących w poszczególnych reprezentacjach. -/
theorem orbitalUp_blocks (k : ℕ) :
    LinearMap.toMatrix (angularBasis k) (angularBasis k) (Matrix.toLin' (orbitalUp k)) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => raising (2*ℓ.val)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  induction j using Fin.cases with
  | zero =>
    rw [angularBasis_up_zero, map_zero]
    by_cases h : a = b
    · subst a
      rw [blockDiagonal'_apply_eq, raising_apply]
      simp
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      rfl
  | succ r =>
    rw [angularBasis_up_succ, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      smul_eq_mul]
    by_cases h : a = b
    · subst a
      rw [blockDiagonal'_apply_eq, raising_apply]
      by_cases hi : i = r.castSucc
      · subst i
        simp
      · have hn : i.val + 1 ≠ r.succ.val := fun e => hi (Fin.ext (Nat.succ.inj e))
        rw [ite_eq_right hn, ite_eq_right (fun e => hi (orbital_mk_injective k b e.symm)),
          mul_zero]
    · rw [blockDiagonal'_apply_ne _ _ _ h,
        ite_eq_right (fun e => h (congrArg (fun q : Orbitals k => q.1) e.symm)), mul_zero]

/-- Operator obniżający rozkłada się na bloki obniżające w tej samej bazie. -/
theorem orbitalDown_blocks (k : ℕ) :
    LinearMap.toMatrix (angularBasis k) (angularBasis k) (Matrix.toLin' (orbitalDown k)) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => lowering (2*ℓ.val)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  induction j using Fin.lastCases with
  | last =>
    rw [angularBasis_down_last, map_zero]
    by_cases h : a = b
    · subst a
      rw [blockDiagonal'_apply_eq, lowering_apply, ite_eq_right (by rw [Fin.val_last]; omega)]
      rfl
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      rfl
  | cast r =>
    rw [angularBasis_down_castSucc, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
      smul_eq_mul]
    by_cases h : a = b
    · subst a
      rw [blockDiagonal'_apply_eq, lowering_apply]
      by_cases hi : i = r.succ
      · subst i
        simp
      · have hn : r.castSucc.val + 1 ≠ i.val := fun e => hi (Fin.ext e.symm)
        rw [ite_eq_right hn, ite_eq_right (fun e => hi (orbital_mk_injective k b e.symm)),
          mul_zero]
    · rw [blockDiagonal'_apply_ne _ _ _ h,
        ite_eq_right (fun e => h (congrArg (fun q : Orbitals k => q.1) e.symm)), mul_zero]

/-- Trzecia składowa rozkłada się w tej samej bazie i w tej samej kolejności. -/
theorem Lz_blocks (k : ℕ) :
    LinearMap.toMatrix (angularBasis k) (angularBasis k) (Matrix.toLin' (L k 2)) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => Jz (2*ℓ.val)) := by
  rw [matrix_in_eigenbasis k (angularBasis k) _ (fun q => (q.1.val : ℂ) - q.2.val)
    (fun q => (joint_spectrum k q).2)]
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [diagonal_apply]
  by_cases h : a = b
  · subst a
    rw [blockDiagonal'_apply_eq, Jz, diagonal_apply]
    by_cases e : i = j
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp only [weight]
      push_cast
      ring
    · rw [ite_eq_right e, ite_eq_right (fun f => e (orbital_mk_injective k b f))]
  · rw [blockDiagonal'_apply_ne _ _ _ h,
      ite_eq_right (fun e => h (congrArg (fun q : Orbitals k => q.1) e))]

/-- Rozkład Clebscha–Gordana jako ścisła równość macierzy wszystkich trzech
generatorów w jednej wspólnej bazie, po jednym bloku każdego spinu 0,…,k. -/
theorem clebsch_gordan (k : ℕ) (a : Fin 3) :
    LinearMap.toMatrix (angularBasis k) (angularBasis k) (Matrix.toLin' (L k a)) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => J (2*ℓ.val) a) := by
  fin_cases a
  · change LinearMap.toMatrix (angularBasis k) (angularBasis k) (Matrix.toLin' (L k 0)) = _
    rw [Lx_ladders, map_smul, map_add, map_smul, map_add, orbitalUp_blocks,
      orbitalDown_blocks, ← blockDiagonal'_add, ← blockDiagonal'_smul]
    rfl
  · change LinearMap.toMatrix (angularBasis k) (angularBasis k) (Matrix.toLin' (L k 1)) = _
    rw [Ly_ladders, map_smul, map_sub, map_smul, map_sub, orbitalUp_blocks,
      orbitalDown_blocks, ← blockDiagonal'_sub, ← blockDiagonal'_smul]
    rfl
  · exact Lz_blocks k

/-- Zmiana bazy jako izomorfizm algebr macierzy. -/
def angularChange (k : ℕ) : Op k ≃ₐ[ℂ] Matrix (Orbitals k) (Orbitals k) ℂ :=
  Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv (angularBasis k))

/-- Rozkład na przekątnej dla dowolnego elementu rzeczywistej algebry `su(2)`. -/
theorem diagonalLie_blocks (k : ℕ) (X : su2) :
    angularChange k (pairLie k (X,X)) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => spinLie (2*ℓ.val) X) := by
  have hz : angularChange k (diagonalLie k (Jz k)) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => Jz (2*ℓ.val)) := Lz_blocks k
  have hu : angularChange k (diagonalLie k (raising k)) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => raising (2*ℓ.val)) := orbitalUp_blocks k
  have hd : angularChange k (diagonalLie k (lowering k)) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => lowering (2*ℓ.val)) := orbitalDown_blocks k
  change angularChange k (diagonalLie k (spinAction k X.val)) = _
  simp only [spinAction, map_add, map_smul, hz, hu, hd]
  rw [← blockDiagonal'_smul, ← blockDiagonal'_smul,
    ← blockDiagonal'_smul, ← blockDiagonal'_add, ← blockDiagonal'_add]
  rfl

/-- Zmiana bazy zachowuje macierzową funkcję wykładniczą. -/
theorem angularChange_exp (k : ℕ) (X : Op k) :
    angularChange k (NormedSpace.exp X) = NormedSpace.exp (angularChange k X) := by
  open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp (angularChange k)
      (angularChange k).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional X

/-- Charakter wykładniczy działania diagonalnego w dowolnym kierunku.
Każdy blok ma spin `ℓ` oraz krotność jeden. -/
theorem diagonal_character_su2 (k : ℕ) (X : su2) (t : ℂ) :
    trace (NormedSpace.exp (t • pairLie k (X,X))) =
      ∑ ℓ : Fin (k+1), trace (NormedSpace.exp (t • spinLie (2*ℓ.val) X)) := by
  rw [← Matrix.trace_map (angularChange k), angularChange_exp, map_smul, diagonalLie_blocks,
    ← blockDiagonal'_smul, exp_blockDiagonal', trace_blockDiagonal']
  open scoped Matrix.Norms.Operator in
    exact Finset.sum_congr rfl fun ℓ _ => congrArg Matrix.trace
      (Pi.coe_exp (𝔸 := fun i : Fin (k+1) => Spin (2*i.val))
        (t • fun i : Fin (k+1) => spinLie (2*i.val) X) ℓ)

/-- Kwadrat przeskalowanego wektora Rungego–Lenza na każdej podpowłoce. -/
theorem angularBasis_square_A (k : ℕ) (q : Orbitals k) :
    square (A k) *ᵥ angularBasis k q =
      (((k : ℂ)+1)^2 - 1 - (q.1.val : ℂ) * (q.1.val + 1 : ℂ)) • angularBasis k q := by
  have h := congrArg (fun X : Op k => X *ᵥ angularBasis k q) (casimir k)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec, (joint_spectrum k q).1] at h
  rw [sub_smul]
  exact eq_sub_of_add_eq' h

/-! ## Unitarność zmiany bazy -/

/-- Kwadrat całkowitego momentu pędu jest hermitowski. -/
theorem square_L_hermitian (k : ℕ) : (square (L k)).IsHermitian := by
  rw [IsHermitian, square, conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [conjTranspose_mul, (L_hermitian k a).eq]

/-- Dwa nieortogonalne wektory własne macierzy hermitowskiej o rzeczywistych
wartościach własnych mają tę samą wartość własną. -/
theorem same_value_of_overlap (k : ℕ) {X : Op k} (hX : X.IsHermitian) {u v : State k}
    {c d : ℂ} (hu : X *ᵥ u = c • u) (hv : X *ᵥ v = d • v)
    (hc : star c = c) (h : star u ⬝ᵥ v ≠ 0) : c = d := by
  have he : star (X *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (X *ᵥ v) := by
    rw [star_mulVec, hX.eq, dotProduct_mulVec]
  rw [hu, hv, star_smul, hc, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at he
  exact mul_right_cancel₀ h he

/-- Różne stany orbitalne są ortogonalne dzięki wspólnym wartościom własnym. -/
theorem angularBasis_orthogonal (k : ℕ) (p q : Orbitals k) (h : p ≠ q) :
    star (angularBasis k p) ⬝ᵥ angularBasis k q = 0 := by
  by_contra hn
  have hl := same_value_of_overlap k (square_L_hermitian k) (joint_spectrum k p).1
    (joint_spectrum k q).1 (by simp) hn
  have hz := same_value_of_overlap k (L_hermitian k 2) (joint_spectrum k p).2
    (joint_spectrum k q).2 (by simp) hn
  exact h (jointLabel_injective k (by rw [jointLabel, jointLabel, hl, hz]))

/-- Sprzężoność drabinek zachowuje normalizację na każdym kolejnym szczeblu. -/
theorem angularBasis_unit (k : ℕ) (p : Orbitals k) :
    star (angularBasis k p) ⬝ᵥ angularBasis k p = 1 := by
  obtain ⟨ℓ,r⟩ := p
  induction r using Fin.induction with
  | zero =>
    rw [angularBasis_apply, angularState]
    change star ((1 : ℂ) • highest k ℓ) ⬝ᵥ ((1 : ℂ) • highest k ℓ) = 1
    rw [one_smul, highest_unit]
  | succ r ih =>
    have he : star (orbitalDown k *ᵥ angularBasis k ⟨ℓ,r.castSucc⟩) ⬝ᵥ angularBasis k ⟨ℓ,r.succ⟩ =
        star (angularBasis k ⟨ℓ,r.castSucc⟩) ⬝ᵥ (orbitalUp k *ᵥ angularBasis k ⟨ℓ,r.succ⟩) := by
      rw [star_mulVec, orbitalDown_adjoint, dotProduct_mulVec]
    have hr : star (rung (2*ℓ.val) r.castSucc) = rung (2*ℓ.val) r.castSucc := by simp [rung]
    rw [angularBasis_down_castSucc, angularBasis_up_succ, star_smul, hr, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ih] at he
    exact mul_left_cancel₀ (rung_ne_zero _ _ r.isLt) he

/-- Macierz współczynników Clebscha–Gordana. Kolumny są stanami orbitalnymi
w bazie tensorowej. Wybór fazy każdego wektora najwyższego pozostaje swobodny. -/
def CG (k : ℕ) : Matrix (Index k) (Orbitals k) ℂ :=
  Matrix.of fun i q => angularBasis k q i

/-- Obie relacje unitarności, mimo odmiennych typów indeksów wierszy i kolumn. -/
theorem CG_unitary (k : ℕ) : (CG k)ᴴ * CG k = 1 ∧ CG k * (CG k)ᴴ = 1 := by
  have h : (CG k)ᴴ * CG k = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    change star (angularBasis k p) ⬝ᵥ angularBasis k q = _
    by_cases e : p = q
    · subst q
      rw [angularBasis_unit, ite_eq_left rfl]
    · rw [angularBasis_orthogonal k p q e, ite_eq_right e]
  exact ⟨h, (Matrix.mul_eq_one_comm_of_equiv (orbitalEquiv k)).mpr h⟩

/-- Współrzędne stanu w bazie orbitalnej przez sprzężenie macierzy współczynników. -/
theorem CG_coordinates (k : ℕ) (v : State k) :
    (CG k)ᴴ *ᵥ v = (angularBasis k).equivFun v := by
  have he : Matrix.toLin' (CG k)ᴴ = (angularBasis k).equivFun.toLinearMap := by
    apply (angularBasis k).ext
    intro q
    rw [Matrix.toLin'_apply]
    have hc : CG k *ᵥ Pi.single q (1 : ℂ) = angularBasis k q := by
      rw [Matrix.mulVec_single_one]
      rfl
    change (CG k)ᴴ *ᵥ angularBasis k q = (angularBasis k).equivFun (angularBasis k q)
    rw [← hc, Matrix.mulVec_mulVec, (CG_unitary k).1, Matrix.one_mulVec, hc]
    funext p
    rw [Module.Basis.equivFun_apply, Module.Basis.repr_self_apply, Pi.single_apply]
    by_cases h : p = q
    · subst q
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  exact LinearMap.congr_fun he v

/-- Zmiana bazy operatora jest dokładnie unitarnym sprzężeniem. -/
theorem angularChange_eq (k : ℕ) (X : Op k) : angularChange k X = (CG k)ᴴ * X * CG k := by
  change LinearMap.toMatrix (angularBasis k) (angularBasis k) (Matrix.toLin' X) = _
  ext p q
  rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, Matrix.mul_assoc, Matrix.mul_apply]
  exact (congrFun (CG_coordinates k (X *ᵥ angularBasis k q)) p).symm

/-- Unitarna postać rozkładu diagonalnego, bez odwołania do abstrakcyjnej zmiany bazy. -/
theorem CG_decomposition (k : ℕ) (a : Fin 3) :
    (CG k)ᴴ * L k a * CG k = Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => J (2*ℓ.val) a) := by
  rw [← angularChange_eq]
  exact clebsch_gordan k a

/-! ## Wielomian charakterystyczny i reguły przejść między blokami -/

/-- Wielomian charakterystyczny daje również krotności algebraiczne podpowłok. -/
theorem square_L_charpoly (k : ℕ) :
    Matrix.charpoly (square (L k)) = ∏ ℓ : Fin (k+1),
      (Polynomial.X - Polynomial.C ((ℓ.val : ℂ) * (ℓ.val + 1 : ℂ))) ^ (2*ℓ.val+1) := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix _ (angularBasis k),
    square_L_diagonal, Matrix.charpoly_diagonal, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Dodatnio zorientowane trójki osi kartezjańskich. -/
def Cycle (a b c : Fin 3) : Prop :=
  (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1)

/-- Przesunięcie cykliczne nie zmienia orientacji. -/
theorem Cycle.rotate {a b c : Fin 3} (h : Cycle a b c) : Cycle b c a := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [Cycle]

/-- Każda oś rozpoczyna dodatnio zorientowaną trójkę. -/
theorem cycle_exists (a : Fin 3) : ∃ b c, Cycle a b c := by
  fin_cases a
  · exact ⟨1,2,Or.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨2,0,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  · exact ⟨0,1,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩

/-- Suma po trzech osiach w kolejności cyklicznej. -/
theorem Cycle.sum {a b c : Fin 3} (h : Cycle a b c) {M : Type} [AddCommMonoid M]
    (f : Fin 3 → M) : ∑ i, f i = f a + f b + f c := by
  rw [Fin.sum_univ_three]
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> abel

/-- Tablica komutatorów obrotów w zadanej orientacji. -/
theorem Cycle.LL {a b c : Fin 3} (h : Cycle a b c) (k : ℕ) :
    ⁅L k a, L k b⁆ = I • L k c := by
  rw [lie_L_L]
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp [Fin.sum_univ_three, epsilon, cross_apply]

/-- Dwa znaki komutatora mieszanego przy tej samej orientacji. -/
theorem Cycle.LA {a b c : Fin 3} (h : Cycle a b c) (k : ℕ) :
    ⁅L k a, A k b⁆ = I • A k c ∧ ⁅L k b, A k a⁆ = -(I • A k c) := by
  rw [lie_L_A, lie_L_A]
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp [Fin.sum_univ_three, epsilon, cross_apply]

/-- Równoległe składowe obu wektorów komutują. -/
theorem lie_L_A_same (k : ℕ) (a : Fin 3) : ⁅L k a, A k a⁆ = 0 := by
  rw [lie_L_A]
  simp [epsilon]

/-- Reguła Leibniza dla komutatora z iloczynem dwóch macierzy. -/
theorem comm_product {k : ℕ} (X Y Z : Op k) :
    ⁅X, Y*Z⁆ = ⁅X,Y⁆ * Z + Y * ⁅X,Z⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, Matrix.mul_assoc]
  abel

/-- Komutator z kwadratem pojedynczej macierzy. -/
theorem comm_square {k : ℕ} (X Y : Op k) :
    ⁅X*X,Y⁆ = X * ⁅X,Y⁆ + ⁅X,Y⁆ * X := by
  simp only [Ring.lie_def, sub_mul, mul_sub, Matrix.mul_assoc]
  abel

/-- Casimir obrotów komutuje z każdą składową momentu pędu. -/
theorem lie_square_L_L (k : ℕ) (a : Fin 3) : ⁅square (L k), L k a⁆ = 0 := by
  obtain ⟨b,c,h⟩ := cycle_exists a
  have hb : ⁅L k b, L k a⁆ = -(I • L k c) := by rw [← lie_skew, h.LL]
  rw [square, h.sum, add_lie, add_lie, comm_square, comm_square, comm_square, lie_self,
    hb, h.rotate.rotate.LL]
  simp only [mul_zero, zero_mul, mul_neg, neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  abel

/-- Komutator z wektorem Rungego–Lenza wyrażony przez iloczyn wektorowy. -/
theorem Cycle.lie_square_A {a b c : Fin 3} (h : Cycle a b c) (k : ℕ) :
    ⁅square (L k), A k a⁆ =
      (-2*I) • (L k b * A k c - L k c * A k b) - (2 : ℂ) • A k a := by
  have hbc : A k c * L k b = L k b * A k c - I • A k a := by
    rw [← (h.rotate.LA k).1, Ring.lie_def, sub_sub_cancel]
  have hcb : A k b * L k c = L k c * A k b - -(I • A k a) := by
    rw [← (h.rotate.LA k).2, Ring.lie_def, sub_sub_cancel]
  rw [square, h.sum, add_lie, add_lie, comm_square, comm_square, comm_square, lie_L_A_same,
    (h.LA k).2, (h.rotate.rotate.LA k).1]
  simp only [mul_zero, zero_mul, mul_neg, neg_mul, Matrix.smul_mul, Matrix.mul_smul, hbc, hcb,
    smul_sub, smul_neg]
  have hii : I • (I • A k a) = - A k a := by rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hii]
  module

/-- Podwójny iloczyn wektorowy z zachowaniem kolejności mnożenia operatorów. -/
theorem Cycle.cross_cross_A {a b c : Fin 3} (h : Cycle a b c) (k : ℕ) :
    L k b * (L k a * A k b - L k b * A k a) -
      L k c * (L k c * A k a - L k a * A k c) =
        I • (L k b * A k c - L k c * A k b) - square (L k) * A k a := by
  have hb : L k b * L k a = L k a * L k b - I • L k c := by
    rw [← h.LL k, Ring.lie_def, sub_sub_cancel]
  have hc : L k c * L k a = I • L k b + L k a * L k c :=
    sub_eq_iff_eq_add.mp (h.rotate.rotate.LL k)
  rw [← zero_add (I • _), ← mul_zero (L k a), ← L_dot_A k, h.sum, square, h.sum]
  simp only [mul_sub, mul_add, add_mul, ← Matrix.mul_assoc, hb, hc, sub_mul, Matrix.smul_mul,
    smul_sub]
  abel

/-- Komutator kwadratu momentu pędu z iloczynem wektorowym. -/
theorem Cycle.lie_square_cross_A {a b c : Fin 3} (h : Cycle a b c) (k : ℕ) :
    ⁅square (L k), L k b * A k c - L k c * A k b⁆ =
      (2*I) • (square (L k) * A k a) := by
  rw [lie_sub, comm_product, comm_product, lie_square_L_L, lie_square_L_L, zero_mul,
    zero_mul, zero_add, zero_add, h.rotate.rotate.lie_square_A, h.rotate.lie_square_A]
  calc
    _ = (-2*I) • (L k b * (L k a * A k b - L k b * A k a) -
        L k c * (L k c * A k a - L k a * A k c)) -
          (2 : ℂ) • (L k b * A k c - L k c * A k b) := by
      simp only [mul_sub, Matrix.mul_smul, smul_sub]
      abel
    _ = _ := by
      rw [h.cross_cross_A, smul_sub, smul_smul, mul_assoc, Complex.I_mul_I]
      module

/-- Podwójny komutator określa dozwolone przejścia między podpowłokami. -/
theorem double_commutator_A (k : ℕ) (a : Fin 3) :
    ⁅square (L k), ⁅square (L k), A k a⁆⁆ =
      (2 : ℂ) • (square (L k) * A k a + A k a * square (L k)) := by
  obtain ⟨b,c,h⟩ := cycle_exists a
  have hI : (-2*I)*(2*I) = 4 := by
    rw [mul_mul_mul_comm, Complex.I_mul_I]
    norm_num
  rw [h.lie_square_A, lie_sub, lie_smul, lie_smul, h.lie_square_cross_A, smul_smul,
    hI, Ring.lie_def]
  module

/-- Tożsamość skalarna dla wpisu `Aₐ` w bazie orbitalnej. -/
theorem A_entry_factor (k : ℕ) (a : Fin 3) (p q : Orbitals k) :
    (((p.1.val : ℂ) - q.1.val - 1) * ((p.1.val : ℂ) - q.1.val + 1) *
      ((p.1.val : ℂ) + q.1.val) * ((p.1.val : ℂ) + q.1.val + 2)) *
        angularChange k (A k a) p q = 0 := by
  have hc : angularChange k (square (L k)) =
      diagonal (fun x : Orbitals k => (x.1.val : ℂ) * (x.1.val + 1 : ℂ)) :=
    square_L_diagonal k
  have h := congrArg (angularChange k) (double_commutator_A k a)
  simp only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, hc] at h
  have he := congrFun (congrFun h p) q
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply] at he
  linear_combination he

/-- Na jednowymiarowym czynniku spinu zero każdy generator znika. -/
theorem J_ground (a : Fin 3) : J 0 a = 0 := by
  have h := spinLie_axis 0 a
  rw [spinLie_ground] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

/-- Wiersz i kolumna obrotów odpowiadające singletowi znikają. -/
theorem L_singlet (k : ℕ) (a : Fin 3) (p : Orbitals k) (hp : p.1.val = 0) (q : Orbitals k) :
    angularChange k (L k a) p q = 0 ∧ angularChange k (L k a) q p = 0 := by
  have hb : angularChange k (L k a) =
      Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => J (2*ℓ.val) a) := clebsch_gordan k a
  rw [hb]
  obtain ⟨i,r⟩ := p
  obtain ⟨j,s⟩ := q
  have hi : i = (0 : Fin (k+1)) := Fin.ext hp
  subst i
  by_cases e : j = 0
  · subst j
    have h0 : J (2*(0 : Fin (k+1)).val) a = 0 := J_ground a
    rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, h0]
    exact ⟨rfl,rfl⟩
  · rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm e), blockDiagonal'_apply_ne _ _ _ e]
    exact ⟨rfl,rfl⟩

/-- Przypadek `ℓ = ℓ' = 0` wymaga użycia komutatora mieszanego.
Sam rozkład wielomianu na czynniki nie wyklucza tego przypadku. -/
theorem A_no_singlet_diagonal (k : ℕ) (a : Fin 3) (p q : Orbitals k)
    (hp : p.1.val = 0) (hq : q.1.val = 0) : angularChange k (A k a) p q = 0 := by
  obtain ⟨b,c,h⟩ := cycle_exists a
  have hx := congrArg (angularChange k) (h.rotate.LA k).1
  rw [Ring.lie_def, map_sub, map_mul, map_mul, map_smul] at hx
  have he := congrFun (congrFun hx p) q
  have hrow (r : Orbitals k) := (L_singlet k b p hp r).1
  have hcol (r : Orbitals k) := (L_singlet k b q hq r).2
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    hrow, hcol, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left Complex.I_ne_zero

/-- Reguła wyboru `Δℓ = ±1` dla każdego niezerowego elementu macierzowego
przeskalowanego wektora Rungego–Lenza na ustalonej powłoce. -/
theorem A_selection (k : ℕ) (a : Fin 3) (p q : Orbitals k)
    (h : ((CG k)ᴴ * A k a * CG k) p q ≠ 0) :
    p.1.val = q.1.val + 1 ∨ q.1.val = p.1.val + 1 := by
  rw [← angularChange_eq] at h
  have hsum : p.1.val + q.1.val ≠ 0 := by
    intro hs
    exact h (A_no_singlet_diagonal k a p q (by omega) (by omega))
  have hs : (p.1.val : ℂ) + q.1.val ≠ 0 := by exact_mod_cast hsum
  have ht : (p.1.val : ℂ) + q.1.val + 2 ≠ 0 := by
    exact_mod_cast (show p.1.val + q.1.val + 2 ≠ 0 by omega)
  have he := (mul_eq_zero.mp (A_entry_factor k a p q)).resolve_right h
  have he' := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ht)).resolve_right hs
  rcases mul_eq_zero.mp he' with he' | he'
  · left
    apply Nat.cast_injective (R := ℂ)
    push_cast
    linear_combination he'
  · right
    apply Nat.cast_injective (R := ℂ)
    push_cast
    linear_combination -he'

/-- Magnetyczna liczba kwantowa w bazie orbitalnej. -/
def magnetic {k : ℕ} (p : Orbitals k) : ℤ := (p.1.val : ℤ) - p.2.val

/-- Diagonalne wpisy `Lz` w bazie orbitalnej są całkowite. -/
theorem angular_Lz_diagonal (k : ℕ) :
    angularChange k (L k 2) = diagonal (fun p : Orbitals k => (magnetic p : ℂ)) := by
  apply matrix_in_eigenbasis k (angularBasis k)
  intro p
  simp only [magnetic, Int.cast_sub, Int.cast_natCast]
  exact (joint_spectrum k p).2

/-- Podwójny komutator osiowy składowych poprzecznych. -/
theorem double_commutator_Lz_A (k : ℕ) (a : Fin 3) (ha : a ≠ 2) :
    ⁅L k 2, ⁅L k 2, A k a⁆⁆ = A k a := by
  have h : Cycle 2 0 1 := Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  have hx := (h.LA k).1
  have hy := (h.rotate.rotate.LA k).2
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rw [hx, lie_smul, hy, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · rw [hy, lie_neg, lie_smul, hx, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- Reguła wyboru dla liczby magnetycznej. Składowa osiowa zachowuje wagę,
a składowe poprzeczne zmieniają ją o jeden. -/
theorem A_magnetic_selection (k : ℕ) (a : Fin 3) (p q : Orbitals k)
    (h : ((CG k)ᴴ * A k a * CG k) p q ≠ 0) :
    if a = 2 then magnetic p = magnetic q else
      magnetic p - magnetic q = 1 ∨ magnetic p - magnetic q = -1 := by
  rw [← angularChange_eq] at h
  split
  next ha =>
    subst a
    have hx := congrArg (angularChange k) (lie_L_A_same k 2)
    rw [Ring.lie_def, map_sub, map_mul, map_mul, map_zero, angular_Lz_diagonal] at hx
    have he := congrFun (congrFun hx p) q
    simp only [Matrix.sub_apply, Matrix.zero_apply, diagonal_mul, mul_diagonal] at he
    have he' : (magnetic p : ℂ) = magnetic q := by
      apply mul_right_cancel₀ h
      rw [mul_comm (magnetic q : ℂ)]
      exact sub_eq_zero.mp he
    exact_mod_cast he'
  next ha =>
    have hx := congrArg (angularChange k) (double_commutator_Lz_A k a ha)
    simp only [Ring.lie_def, map_sub, map_mul, angular_Lz_diagonal] at hx
    have he := congrFun (congrFun hx p) q
    simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal] at he
    have hs : ((magnetic p : ℂ) - magnetic q)^2 = 1 := by
      apply mul_right_cancel₀ h
      linear_combination he
    exact_mod_cast (sq_eq_one_iff.mp hs)

/-- Algebra macierzy zachowujących sumę podpowłok o numerach `ℓ ≤ d`.
Odpowiedni blok pod przekątną musi być zerowy. -/
def preservingBelow (k d : ℕ) : Subalgebra ℂ (Matrix (Orbitals k) (Orbitals k) ℂ) where
  carrier := {X | ∀ p q : Orbitals k, d < p.1.val → q.1.val ≤ d → X p q = 0}
  add_mem' := by
    intro X Y hx hy p q hp hq
    rw [Matrix.add_apply, hx p q hp hq, hy p q hp hq, zero_add]
  mul_mem' := by
    intro X Y hx hy p q hp hq
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    rcases le_or_gt r.1.val d with hr | hr
    · rw [hx p r hp hr, zero_mul]
    · rw [hy r q hr hq, mul_zero]
  algebraMap_mem' := by
    intro c p q hp hq
    have e : p ≠ q := by intro h; subst q; omega
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, ite_eq_right e,
      smul_zero]

/-- Żadne dwie kolejne podpowłoki nie są całkowicie rozdzielone.
Gdyby zniknęły wszystkie wpisy z `d` do `d+1`, sześć generatorów zachowywałoby
sumę pierwszych `d+1` bloków, wbrew pełności generowanej algebry. -/
theorem A_crosses_cut (k d : ℕ) (hd : d < k) :
    ∃ (a : Fin 3) (p q : Orbitals k), p.1.val = d+1 ∧ q.1.val = d ∧
      ((CG k)ᴴ * A k a * CG k) p q ≠ 0 := by
  by_contra! h
  let S := preservingBelow k d
  have hs : S.comap (angularChange k).toAlgHom = ⊤ := by
    apply shell_generates
    · rintro a ⟨i,r⟩ ⟨j,s⟩ hi hj
      change d < i.val at hi
      change j.val ≤ d at hj
      change angularChange k (L k a) ⟨i,r⟩ ⟨j,s⟩ = 0
      have hb : angularChange k (L k a) =
          Matrix.blockDiagonal' (fun ℓ : Fin (k+1) => J (2*ℓ.val) a) := clebsch_gordan k a
      rw [hb, blockDiagonal'_apply_ne _ _ _ (show i ≠ j by omega)]
    · intro a p q hp hq
      change angularChange k (A k a) p q = 0
      rw [angularChange_eq]
      by_contra hn
      have hsel := A_selection k a p q hn
      exact hn (h a p q (by omega) (by omega))
  let p : Orbitals k := ⟨⟨d+1,by omega⟩,0⟩
  let q : Orbitals k := ⟨⟨d,by omega⟩,0⟩
  have hm : (angularChange k).symm (Matrix.single p q (1 : ℂ)) ∈
      S.comap (angularChange k).toAlgHom := by rw [hs]; trivial
  change angularChange k ((angularChange k).symm (Matrix.single p q (1 : ℂ))) ∈ S at hm
  rw [AlgEquiv.apply_symm_apply] at hm
  have hh := hm p q (Nat.lt_succ_self d) (le_refl d)
  rw [Matrix.single_apply_same] at hh
  exact one_ne_zero hh

/-- Dwie podpowłoki są połączone przez co najmniej jedną składową `A`
dokładnie wtedy, gdy ich liczby orbitalne różnią się o jeden.
W dozwolonym bloku stwierdzamy istnienie co najmniej jednego niezerowego wpisu. -/
theorem A_subshell_iff (k : ℕ) (r s : Fin (k+1)) :
    (∃ (a : Fin 3) (p q : Orbitals k), p.1 = r ∧ q.1 = s ∧
      ((CG k)ᴴ * A k a * CG k) p q ≠ 0) ↔
      r.val = s.val + 1 ∨ s.val = r.val + 1 := by
  constructor
  · rintro ⟨a,p,q,rfl,rfl,h⟩
    exact A_selection k a p q h
  rintro (hr | hs)
  · obtain ⟨a,p,q,hp,hq,h⟩ := A_crosses_cut k s.val (by omega)
    exact ⟨a,p,q,Fin.ext (hp.trans hr.symm),Fin.ext hq,h⟩
  · obtain ⟨a,p,q,hp,hq,h⟩ := A_crosses_cut k r.val (by omega)
    refine ⟨a,q,p,Fin.ext hq,Fin.ext (hp.trans hs.symm),?_⟩
    have hh : ((CG k)ᴴ * A k a * CG k).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, (A_hermitian k a).eq,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    intro he
    apply h
    rw [← hh.apply p q, he, star_zero]

end SeedCore.L5_SO4Shell
end

namespace SeedCore.L5_SO4Shell

/-! ## Audyt zależności -/

#print axioms Index
#print axioms State
#print axioms Op
#print axioms index_card
#print axioms state_finrank
#print axioms leftAlg
#print axioms rightAlg
#print axioms leftAlg_apply
#print axioms rightAlg_apply
#print axioms left_mul_right
#print axioms left_right_commute
#print axioms lie_left_right
#print axioms Jplus
#print axioms Jminus
#print axioms L
#print axioms A
#print axioms square
#print axioms Jplus_eq
#print axioms Jminus_eq
#print axioms Jplus_hermitian
#print axioms Jminus_hermitian
#print axioms L_hermitian
#print axioms A_hermitian
#print axioms lie_mapped_J
#print axioms lie_plus_plus
#print axioms lie_minus_minus
#print axioms lie_plus_minus
#print axioms lie_minus_plus
#print axioms lie_L_L
#print axioms lie_L_A
#print axioms lie_A_L
#print axioms lie_A_A
#print axioms square_mapped_J
#print axioms square_plus
#print axioms square_minus
#print axioms square_plus_eq_minus
#print axioms L_dot_A
#print axioms A_dot_L
#print axioms square_L_add_square_A
#print axioms casimir
#print axioms map_commutator
#print axioms pairLie
#print axioms pairLie_apply
#print axioms pairLie_skew_trace
#print axioms pairLie_plus
#print axioms pairLie_minus
#print axioms pairLie_L
#print axioms pairLie_A
#print axioms pairLie_trace_second
#print axioms pairLie_trace_first
#print axioms pairLie_injective
#print axioms pairLie_ground
#print axioms V
#print axioms tensorBasis
#print axioms tensorCoords
#print axioms pairLie_tensor
#print axioms pairLie_mulVec_tensor
#print axioms chiral_generates
#print axioms shell_generates
#print axioms irreducible
#print axioms pairLie_irreducible
#print axioms Orbitals
#print axioms totalWeight
#print axioms Lz_diagonal
#print axioms orbitalEquiv
#print axioms orbitalEquiv_weight
#print axioms diagonal_weights
#print axioms orbital_count
#print axioms trace_exp_diagonal
#print axioms diagonal_character
#print axioms diagonalEigenCoords
#print axioms totalWeight_eq_nat
#print axioms weightFiber
#print axioms Lz_eigenspace_finrank
#print axioms diagonalLie
#print axioms orbitalUp
#print axioms orbitalDown
#print axioms orbitalDown_adjoint
#print axioms lie_Lz_up
#print axioms lie_Lz_down
#print axioms lie_up_down
#print axioms orbitalUp_maps
#print axioms exists_highest
#print axioms Lx_ladders
#print axioms Ly_ladders
#print axioms square_L_ladders
#print axioms exists_unit_highest
#print axioms highest
#print axioms highest_spec
#print axioms highest_unit
#print axioms chain
#print axioms chain_Lz
#print axioms chain_up
#print axioms chain_ne_zero
#print axioms chain_end
#print axioms chain_square_L
#print axioms chainScale
#print axioms chainScale_succ
#print axioms chainScale_ne_zero
#print axioms angularState
#print axioms angularState_ne_zero
#print axioms angularState_Lz
#print axioms angularState_square_L
#print axioms jointLabel
#print axioms angularValue_injective
#print axioms jointLabel_injective
#print axioms angularState_independent
#print axioms angularBasis
#print axioms angularBasis_apply
#print axioms joint_spectrum
#print axioms matrix_in_eigenbasis
#print axioms square_L_diagonal
#print axioms square_L_spectrum
#print axioms eigenspace_finrank_of_basis
#print axioms angularFiber
#print axioms square_L_eigenspace_finrank
#print axioms angularBasis_up_zero
#print axioms angularBasis_up_succ
#print axioms angularBasis_down_last
#print axioms angularBasis_down_castSucc
#print axioms orbital_mk_injective
#print axioms orbitalUp_blocks
#print axioms orbitalDown_blocks
#print axioms Lz_blocks
#print axioms clebsch_gordan
#print axioms angularChange
#print axioms diagonalLie_blocks
#print axioms angularChange_exp
#print axioms diagonal_character_su2
#print axioms angularBasis_square_A
#print axioms square_L_hermitian
#print axioms same_value_of_overlap
#print axioms angularBasis_orthogonal
#print axioms angularBasis_unit
#print axioms CG
#print axioms CG_unitary
#print axioms CG_coordinates
#print axioms angularChange_eq
#print axioms CG_decomposition
#print axioms square_L_charpoly
#print axioms Cycle
#print axioms Cycle.rotate
#print axioms cycle_exists
#print axioms Cycle.sum
#print axioms Cycle.LL
#print axioms Cycle.LA
#print axioms lie_L_A_same
#print axioms comm_product
#print axioms comm_square
#print axioms lie_square_L_L
#print axioms Cycle.lie_square_A
#print axioms Cycle.cross_cross_A
#print axioms Cycle.lie_square_cross_A
#print axioms double_commutator_A
#print axioms A_entry_factor
#print axioms J_ground
#print axioms L_singlet
#print axioms A_no_singlet_diagonal
#print axioms A_selection
#print axioms magnetic
#print axioms angular_Lz_diagonal
#print axioms double_commutator_Lz_A
#print axioms A_magnetic_selection
#print axioms preservingBelow
#print axioms A_crosses_cut
#print axioms A_subshell_iff

end SeedCore.L5_SO4Shell
