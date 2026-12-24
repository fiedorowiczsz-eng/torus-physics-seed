import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.CrossProduct
import SeedCore.L5_FockSphereAndMadelungBounds
import SeedCore.L5_GeorgiGlashowSpectrum

/-!
# Rzeczywista algebra obrotów sfery Focka i jej dwa czynniki chiralne

Współrzędne w ℝ⁴ mają kolejność z `fockForward`. Przyjmujemy działanie na
kolumnach, komutator XY − YX i orientację e₁ × e₂ = e₃. W Lean osie mają
indeksy 0, 1, 2. Czwarta współrzędna ma indeks 3.

`so4Equiv` działa na pełnych algebrach macierzowych. Wzory na generatory
i `existsUnique_of_i_brackets` dają interfejs do innych reprezentacji.
`defining_LA` oraz `leftRep_LA_ne` rozdzielają dwie różne wartości L·A.
`fock_tangent_iff` identyfikuje działanie na kierunkach stycznych do S³.
Nie zakładamy równania ruchu atomu wodoru ani nie wyprowadzamy go tutaj.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_SO4Lie

open Matrix
open SeedCore.L5_FockSphereAndMadelungBounds
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_SpinMagneticAndNoether (sigmaMat)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Trójka rzeczywistych współczynników w orientacji prawoskrętnej. -/
abbrev V := Fin 3 → ℝ

/-- Macierze rzeczywiste w reprezentacji definiującej. -/
abbrev M₄ := Matrix (Fin 4) (Fin 4) ℝ

/-- Macierze zespolone w reprezentacji spinorowej. -/
abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ

/-- Pełna zwarta algebra ortogonalna z Mathlib. -/
abbrev so4 : Type := ↥(LieAlgebra.Orthogonal.so (Fin 4) ℝ)

/-- Antysymetria jest jedynym warunkiem po stronie ortogonalnej. -/
theorem mem_so4 (X : M₄) : X ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ ↔ Xᵀ = -X :=
  LieAlgebra.Orthogonal.mem_so _ _ _

/-- Pełna rzeczywista podalgebra bezśladowych macierzy antyhermitowskich. -/
def su2Algebra : LieSubalgebra ℝ M₂ where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    exact ⟨by rw [conjTranspose_add, hX.1, hY.1, neg_add],
      by rw [trace_add, hX.2, hY.2, zero_add]⟩
  smul_mem' := by
    intro c X hX
    exact ⟨by rw [conjTranspose_smul, star_trivial, hX.1, smul_neg],
      by rw [trace_smul, hX.2, smul_zero]⟩
  lie_mem' := by
    intro X Y hX hY
    refine ⟨?_, LieAlgebra.matrix_trace_commutator_zero _ _ _ _⟩
    rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      hX.1, hY.1, neg_mul_neg, neg_mul_neg, neg_sub]

/-- Typ elementów algebry su(2) nad ℝ. -/
abbrev su2 : Type := ↥su2Algebra

/-- Oba warunki po stronie unitarnej, bez ograniczenia do zadanej rodziny. -/
theorem mem_su2 (X : M₂) : X ∈ su2Algebra ↔ Xᴴ = -X ∧ X.trace = 0 := Iff.rfl

/-- W konwencji hermitowskiej modułu Georgiego–Glashowa generator ma postać iX. -/
theorem mem_su2_iff_hermitian (X : M₂) :
    X ∈ su2Algebra ↔ IsSu2Alg (Complex.I • X) := by
  rw [mem_su2, IsSu2Alg, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    trace_smul, neg_smul, ← smul_neg, smul_right_inj Complex.I_ne_zero, neg_eq_iff_eq_neg]
  simp

/-- Macierz blokowa [ℓ×, a / −aᵀ, 0]. W szczególności A(a) wysyła e₄ na (a,0). -/
def rotation (l a : V) : M₄ :=
  !![0, -l 2, l 1, a 0;
     l 2, 0, -l 0, a 1;
     -l 1, l 0, 0, a 2;
     -a 0, -a 1, -a 2, 0]

/-- Każda para trójek wyznacza element so(4). -/
theorem rotation_mem (l a : V) : rotation l a ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
  rw [mem_so4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

/-- Odczyt sześciu współczynników bez rozwiązywania układu równań. -/
def readRotation (X : so4) : V × V :=
  (![X.val 2 1, X.val 0 2, X.val 1 0], ![X.val 0 3, X.val 1 3, X.val 2 3])

/-- Odtworzenie dowolnej macierzy antysymetrycznej z sześciu wpisów. -/
theorem rotation_read (X : so4) :
    rotation (readRotation X).1 (readRotation X).2 = X.val := by
  have skew (i j : Fin 4) : X.val j i = -X.val i j :=
    congrFun (congrFun ((mem_so4 X.val).mp X.property) i) j
  have diag (i : Fin 4) : X.val i i = 0 := by linarith [skew i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, readRotation, diag] <;> exact (skew _ _).symm

/-- Współrzędne względem wszystkich L i A dają równoważność liniową. -/
def rotationEquiv : (V × V) ≃ₗ[ℝ] so4 where
  toFun p := ⟨rotation p.1 p.2, rotation_mem _ _⟩
  invFun := readRotation
  left_inv p := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv X := Subtype.ext (rotation_read X)
  map_add' p q := by
    apply Subtype.ext
    change rotation (p.1 + q.1) (p.2 + q.2) = rotation p.1 p.2 + rotation q.1 q.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation, add_comm]
  map_smul' c p := by
    apply Subtype.ext
    change rotation (c • p.1) (c • p.2) = c • rotation p.1 p.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation]

/-- Generatory Pauliego w normalizacji −i (v·σ)/2 zapisane parami (Re, Im). -/
def spin (v : V) : M₂ :=
  !![⟨0, -v 2 / 2⟩, ⟨-v 1 / 2, -v 0 / 2⟩;
     ⟨v 1 / 2, -v 0 / 2⟩, ⟨0, v 2 / 2⟩]

/-- Macierz spinowa należy do rzeczywistej su(2). -/
theorem spin_mem (v : V) : spin v ∈ su2Algebra := by
  rw [mem_su2, trace_fin_two]
  constructor
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [spin] <;> ring
  · apply Complex.ext <;> simp [spin]
    ring

/-- Współczynniki odczytane z pierwszego wiersza. -/
def readSpin (X : su2) : V :=
  ![-2 * (X.val 0 1).im, -2 * (X.val 0 1).re, -2 * (X.val 0 0).im]

/-- Odtworzenie dowolnej macierzy antyhermitowskiej bez śladu. -/
theorem spin_read (X : su2) : spin (readSpin X) = X.val := by
  obtain ⟨h, ht⟩ := (mem_su2 X.val).mp X.property
  have h00 : star (X.val 0 0) = -X.val 0 0 := congrFun (congrFun h 0) 0
  have h10 : star (X.val 0 1) = -X.val 1 0 := congrFun (congrFun h 1) 0
  have hr : (X.val 0 0).re = 0 := by
    have := congrArg Complex.re h00
    simp at this
    linarith
  have h11 : X.val 1 1 = -X.val 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa only [trace_fin_two] using ht)
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spin, readSpin, ← neg_eq_iff_eq_neg.mpr h10, h11, hr] <;> ring

/-- Współrzędne Pauliego parametryzują całą rzeczywistą su(2). -/
def spinEquiv : V ≃ₗ[ℝ] su2 where
  toFun v := ⟨spin v, spin_mem v⟩
  invFun := readSpin
  left_inv v := by
    funext i
    fin_cases i <;> simp [readSpin, spin] <;> ring
  right_inv X := Subtype.ext (spin_read X)
  map_add' v w := by
    apply Subtype.ext
    change spin (v + w) = spin v + spin w
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [spin] <;> ring
  map_smul' c v := by
    apply Subtype.ext
    change spin (c • v) = c • spin v
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [spin] <;> ring

/-! ## Komutatory i izomorfizm chiralny -/

/-- Komutator dowolnych dwóch elementów so(4) we współrzędnych (L,A).
Znak plus przy a × b odpowiada zwartej algebrze so(4). -/
theorem rotation_bracket (l a m b : V) :
    ⁅rotationEquiv (l, a), rotationEquiv (m, b)⁆ =
      rotationEquiv (l ⨯₃ m + a ⨯₃ b, l ⨯₃ b + a ⨯₃ m) := by
  apply rotationEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  let Z := rotation l a * rotation m b - rotation m b * rotation l a
  change (![Z 2 1, Z 0 2, Z 1 0], ![Z 0 3, Z 1 3, Z 2 3]) = _
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [Z, rotation, cross_apply] <;> ring

/-- Przy normalizacji −iσ/2 komutator jest dokładnie iloczynem wektorowym. -/
theorem spin_bracket (v w : V) : ⁅spinEquiv v, spinEquiv w⁆ = spinEquiv (v ⨯₃ w) := by
  apply spinEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  let Z := spin v * spin w - spin w * spin v
  change ![-2 * (Z 0 1).im, -2 * (Z 0 1).re, -2 * (Z 0 0).im] = _
  funext i
  fin_cases i <;> simp [Z, spin, cross_apply] <;> ring

/-- Zmiana współczynników z bazy (L,A) na bazę ((L+A)/2,(L−A)/2).
Współczynniki w obrazie mają postać (ℓ+a,ℓ−a), bez drugiego czynnika 1/2. -/
def chiralCoords : (V × V) ≃ₗ[ℝ] (V × V) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun q := ((1 / 2 : ℝ) • (q.1 + q.2), (1 / 2 : ℝ) • (q.1 - q.2))
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp <;> ring
  right_inv q := by
    apply Prod.ext <;> funext i <;> simp <;> ring
  map_add' p q := by
    apply Prod.ext <;> simp <;> abel
  map_smul' c p := by
    apply Prod.ext <;> simp [smul_add, smul_sub]

/-- Liniowa część izomorfizmu. Odwrotność działa na całym iloczynie su(2) × su(2). -/
def chiralLinear : so4 ≃ₗ[ℝ] (su2 × su2) :=
  rotationEquiv.symm.trans (chiralCoords.trans (spinEquiv.prodCongr spinEquiv))

/-- Obraz elementu o dowolnych współczynnikach ℓ, a. -/
theorem chiralLinear_rotation (l a : V) :
    chiralLinear (rotationEquiv (l, a)) = (spinEquiv (l + a), spinEquiv (l - a)) := by
  simp only [chiralLinear, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- Zachowanie nawiasu w obu czynnikach jednocześnie. -/
theorem chiralLinear_bracket (X Y : so4) :
    chiralLinear ⁅X, Y⁆ = ⁅chiralLinear X, chiralLinear Y⁆ := by
  obtain ⟨⟨l, a⟩, rfl⟩ := rotationEquiv.surjective X
  obtain ⟨⟨m, b⟩, rfl⟩ := rotationEquiv.surjective Y
  rw [rotation_bracket, chiralLinear_rotation, chiralLinear_rotation, chiralLinear_rotation,
    LieAlgebra.Prod.bracket_apply]
  apply Prod.ext <;> simp only [spin_bracket] <;> apply congrArg spinEquiv <;>
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] <;> abel

/-- Ścisły izomorfizm rzeczywistych algebr Liego so(4) ≃ su(2) ⊕ su(2). -/
def so4Equiv : so4 ≃ₗ⁅ℝ⁆ (su2 × su2) where
  __ := chiralLinear
  map_lie' := chiralLinear_bracket _ _

/-- Jawny wzór na izomorfizm. -/
theorem so4Equiv_rotation (l a : V) :
    so4Equiv (rotationEquiv (l, a)) = (spinEquiv (l + a), spinEquiv (l - a)) :=
  chiralLinear_rotation l a

/-- Odwrotność izomorfizmu dla dowolnych dwóch macierzy z su(2). -/
theorem so4Equiv_symm (X Y : su2) :
    so4Equiv.symm (X, Y) = rotationEquiv
      ((1 / 2 : ℝ) • (readSpin X + readSpin Y), (1 / 2 : ℝ) • (readSpin X - readSpin Y)) :=
  rfl

/-- Sześć rzeczywistych stopni swobody macierzy antysymetrycznej. -/
theorem finrank_so4 : Module.finrank ℝ so4 = 6 := by
  rw [← rotationEquiv.finrank_eq, Module.finrank_prod]
  simp [V]

/-- Trzy rzeczywiste stopnie swobody macierzy z su(2). -/
theorem finrank_su2 : Module.finrank ℝ su2 = 3 := by
  rw [← spinEquiv.finrank_eq]
  simp [V]

/-! ## Generatory i pełne relacje dla dowolnych kierunków -/

/-- Obrót przestrzenny. Dla wektora (x,t) daje (v × x,0). -/
def L : V →ₗ[ℝ] so4 := rotationEquiv.toLinearMap.comp (LinearMap.inl ℝ V V)

/-- Obrót w płaszczyźnie v, e₄. Dla (x,t) daje (tv,−v·x). -/
def A : V →ₗ[ℝ] so4 := rotationEquiv.toLinearMap.comp (LinearMap.inr ℝ V V)

/-- Generator dodatniej chiralności. -/
def Jplus : V →ₗ[ℝ] so4 := (1 / 2 : ℝ) • (L + A)

/-- Generator ujemnej chiralności. -/
def Jminus : V →ₗ[ℝ] so4 := (1 / 2 : ℝ) • (L - A)

/-- Macierz generatora L. -/
theorem L_val (v : V) : (L v).val = rotation v 0 := rfl

/-- Macierz generatora A. -/
theorem A_val (v : V) : (A v).val = rotation 0 v := rfl

/-- Rozkład na część przestrzenną i część mieszającą czwartą współrzędną. -/
theorem rotation_LA (l a : V) : rotationEquiv (l, a) = L l + A a := by
  change _ = rotationEquiv (l, 0) + rotationEquiv (0, a)
  rw [← map_add]
  simp

/-- Zapis J₊ w bazie L,A. -/
theorem Jplus_eq (v : V) : Jplus v = (1 / 2 : ℝ) • (L v + A v) := rfl

/-- Zapis J₋ w bazie L,A. -/
theorem Jminus_eq (v : V) : Jminus v = (1 / 2 : ℝ) • (L v - A v) := rfl

/-- Obrót przestrzenny działa tak samo w obu czynnikach. -/
theorem so4Equiv_L (v : V) : so4Equiv (L v) = (spinEquiv v, spinEquiv v) := by
  simpa [L] using so4Equiv_rotation v 0

/-- Obrazy A mają przeciwne znaki. -/
theorem so4Equiv_A (v : V) : so4Equiv (A v) = (spinEquiv v, -spinEquiv v) := by
  simpa [A] using so4Equiv_rotation 0 v

/-- Dodatnia chiralność trafia dokładnie do pierwszej su(2). -/
theorem so4Equiv_Jplus (v : V) : so4Equiv (Jplus v) = (spinEquiv v, 0) := by
  rw [Jplus_eq, map_smul, map_add, so4Equiv_L, so4Equiv_A]
  apply Prod.ext <;> simp [← two_smul ℝ, smul_smul]

/-- Ujemna chiralność trafia dokładnie do drugiej su(2). -/
theorem so4Equiv_Jminus (v : V) : so4Equiv (Jminus v) = (0, spinEquiv v) := by
  rw [Jminus_eq, map_smul, map_sub, so4Equiv_L, so4Equiv_A]
  apply Prod.ext <;> simp [← two_smul ℝ, smul_smul]

/-- L jest sumą obu chiralności. -/
theorem L_eq_J (v : V) : L v = Jplus v + Jminus v := by
  apply so4Equiv.injective
  simp [so4Equiv_L, so4Equiv_Jplus, so4Equiv_Jminus]

/-- A jest różnicą obu chiralności. -/
theorem A_eq_J (v : V) : A v = Jplus v - Jminus v := by
  apply so4Equiv.injective
  simp [so4Equiv_A, so4Equiv_Jplus, so4Equiv_Jminus]

/-- [L(v),L(w)] = L(v × w). -/
theorem bracket_LL (v w : V) : ⁅L v, L w⁆ = L (v ⨯₃ w) := by
  simpa [L] using rotation_bracket v 0 w 0

/-- [L(v),A(w)] = A(v × w). -/
theorem bracket_LA (v w : V) : ⁅L v, A w⁆ = A (v ⨯₃ w) := by
  simpa [L, A] using rotation_bracket v 0 0 w

/-- [A(v),L(w)] = A(v × w). -/
theorem bracket_AL (v w : V) : ⁅A v, L w⁆ = A (v ⨯₃ w) := by
  simpa [L, A] using rotation_bracket 0 v w 0

/-- [A(v),A(w)] = L(v × w). -/
theorem bracket_AA (v w : V) : ⁅A v, A w⁆ = L (v ⨯₃ w) := by
  simpa [L, A] using rotation_bracket 0 v 0 w

/-- Komutator dodatnich generatorów chiralnych. -/
theorem bracket_Jplus (v w : V) : ⁅Jplus v, Jplus w⁆ = Jplus (v ⨯₃ w) := by
  apply so4Equiv.injective
  simp [so4Equiv_Jplus, spin_bracket]

/-- Komutator ujemnych generatorów chiralnych. -/
theorem bracket_Jminus (v w : V) : ⁅Jminus v, Jminus w⁆ = Jminus (v ⨯₃ w) := by
  apply so4Equiv.injective
  simp [so4Equiv_Jminus, spin_bracket]

/-- Oba czynniki komutują dla dowolnych kierunków. -/
theorem bracket_mixed (v w : V) : ⁅Jplus v, Jminus w⁆ = 0 := by
  apply so4Equiv.injective
  simp [so4Equiv_Jplus, so4Equiv_Jminus]

/-- Dodatnie osie kartezjańskie. Fizyczne indeksy 1, 2, 3 mają w Lean numery 0, 1, 2. -/
def axis (i : Fin 3) : V := Pi.single i 1

/-- Jawne ustalenie orientacji cyklicznej. -/
theorem axis_cycle (i : Fin 3) : axis i ⨯₃ axis (i + 1) = axis (i + 2) := by
  funext k
  fin_cases i <;> fin_cases k <;> norm_num [axis, Pi.single_apply, cross_apply]

/-- Trzy znaki w konwencji 1,2,3 oraz obie pozostałe permutacje cykliczne. -/
theorem cyclic_brackets (i : Fin 3) :
    ⁅L (axis i), L (axis (i + 1))⁆ = L (axis (i + 2)) ∧
    ⁅L (axis i), A (axis (i + 1))⁆ = A (axis (i + 2)) ∧
    ⁅A (axis i), A (axis (i + 1))⁆ = L (axis (i + 2)) := by
  rw [bracket_LL, bracket_LA, bracket_AA, axis_cycle]
  exact ⟨rfl, rfl, rfl⟩

/-- Identyfikacja z macierzami Pauliego z modułu 31B.
W konwencji hermitowskiej iTᵢ = σᵢ/2. -/
theorem spin_axis_pauli (i : Fin 3) :
    Complex.I • (spinEquiv (axis i)).val = (1 / 2 : ℂ) • sigmaMat i := by
  change Complex.I • spin (axis i) = _
  ext j k : 2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
    norm_num [spin, axis, Pi.single_apply, sigmaMat]

/-! ## Przedstawienie przez sześć generatorów

Same relacje dwóch komutujących trójek wystarczają do przedłużenia
przypisania na generatorach do jedynego homomorfizmu z całej so(4).
Pozwala to stosować izomorfizm również do macierzy innych rozmiarów.
-/

/-- Cała so(4) we współrzędnych chiralnych, niezależnych w obu czynnikach. -/
def chiralBasis : (V × V) ≃ₗ[ℝ] so4 :=
  (spinEquiv.prodCongr spinEquiv).trans so4Equiv.symm.toLinearEquiv

/-- Jawne działanie mapy współrzędnych chiralnych. -/
theorem chiralBasis_apply (v w : V) : chiralBasis (v, w) = Jplus v + Jminus w := by
  apply so4Equiv.injective
  change so4Equiv (so4Equiv.symm (spinEquiv v, spinEquiv w)) = _
  simp [so4Equiv_Jplus, so4Equiv_Jminus]

/-- W bazie chiralnej oba iloczyny wektorowe są niezależne. -/
theorem chiralBasis_bracket (p q : V × V) :
    ⁅chiralBasis p, chiralBasis q⁆ = chiralBasis (p.1 ⨯₃ q.1, p.2 ⨯₃ q.2) := by
  obtain ⟨v, w⟩ := p
  obtain ⟨x, y⟩ := q
  apply so4Equiv.injective
  simp [chiralBasis, spin_bracket]

/-- Rozwinięcie dowolnego kierunku w trzech osiach kartezjańskich. -/
theorem axis_expansion (v : V) :
    v = v 0 • axis 0 + v 1 • axis 1 + v 2 • axis 2 := by
  funext i
  fin_cases i <;> simp [axis]

section Lift

variable {B : Type*} [LieRing B] [LieAlgebra ℝ B]

/-- Przedłużenie trzech wartości do mapy liniowej na ℝ³. -/
def onAxes (P : Fin 3 → B) : V →ₗ[ℝ] B where
  toFun v := v 0 • P 0 + v 1 • P 1 + v 2 • P 2
  map_add' v w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c v := by simp [smul_add, smul_smul]

/-- Przedłużenie przyjmuje zadane wartości na osiach. -/
theorem onAxes_axis (P : Fin 3 → B) (i : Fin 3) : onAxes P (axis i) = P i := by
  fin_cases i <;> simp [onAxes, axis]

/-- Trzy komutatory cykliczne dają relację dla dowolnych dwóch kierunków. -/
theorem onAxes_bracket (P : Fin 3 → B)
    (h : ∀ i : Fin 3, ⁅P i, P (i + 1)⁆ = P (i + 2)) (v w : V) :
    ⁅onAxes P v, onAxes P w⁆ = onAxes P (v ⨯₃ w) := by
  have h01 : ⁅P 0, P 1⁆ = P 2 := h 0
  have h12 : ⁅P 1, P 2⁆ = P 0 := h 1
  have h20 : ⁅P 2, P 0⁆ = P 1 := h 2
  have h10 : ⁅P 1, P 0⁆ = -P 2 := by rw [← lie_skew, h01]
  have h21 : ⁅P 2, P 1⁆ = -P 0 := by rw [← lie_skew, h12]
  have h02 : ⁅P 0, P 2⁆ = -P 1 := by rw [← lie_skew, h20]
  simp only [onAxes, LinearMap.coe_mk, AddHom.coe_mk, add_lie, lie_add, smul_lie, lie_smul,
    lie_self, h01, h12, h20, h10, h21, h02, smul_zero, smul_add, smul_smul, smul_neg, cross_apply,
    Matrix.cons_val, sub_smul, mul_comm]
  abel

/-- Dziewięć zerowych komutatorów mieszanych wystarcza dla wszystkich kierunków. -/
theorem onAxes_mixed (P Q : Fin 3 → B) (h : ∀ i j, ⁅P i, Q j⁆ = 0) (v w : V) :
    ⁅onAxes P v, onAxes Q w⁆ = 0 := by
  simp [onAxes, add_lie, lie_add, smul_lie, lie_smul, h]

/-- Jedyny homomorfizm rzeczywistych algebr Liego zadany przez dwie komutujące
trójki. Wymaga jedynie relacji cyklicznych w każdej trójce i komutowania między nimi. -/
theorem existsUnique_chiralHom (P Q : Fin 3 → B)
    (hP : ∀ i : Fin 3, ⁅P i, P (i + 1)⁆ = P (i + 2))
    (hQ : ∀ i : Fin 3, ⁅Q i, Q (i + 1)⁆ = Q (i + 2))
    (hPQ : ∀ i j, ⁅P i, Q j⁆ = 0) :
    ∃! ρ : so4 →ₗ⁅ℝ⁆ B, ∀ i, ρ (Jplus (axis i)) = P i ∧ ρ (Jminus (axis i)) = Q i := by
  have hQP (i j) : ⁅Q i, P j⁆ = 0 := by rw [← lie_skew, hPQ, neg_zero]
  let f := ((onAxes P).coprod (onAxes Q)).comp chiralBasis.symm.toLinearMap
  have hf (v w : V) : f (chiralBasis (v, w)) = onAxes P v + onAxes Q w := by
    simp [f]
  have hom (X Y : so4) : f ⁅X, Y⁆ = ⁅f X, f Y⁆ := by
    obtain ⟨⟨v, w⟩, rfl⟩ := chiralBasis.surjective X
    obtain ⟨⟨x, y⟩, rfl⟩ := chiralBasis.surjective Y
    rw [chiralBasis_bracket, hf, hf, hf, add_lie, lie_add, lie_add,
      onAxes_bracket P hP, onAxes_bracket Q hQ, onAxes_mixed P Q hPQ,
      onAxes_mixed Q P hQP, zero_add, add_zero]
  let ρ : so4 →ₗ⁅ℝ⁆ B := { f with map_lie' := hom _ _ }
  have hρ (i) : ρ (Jplus (axis i)) = P i ∧ ρ (Jminus (axis i)) = Q i := by
    change f (Jplus (axis i)) = _ ∧ f (Jminus (axis i)) = _
    constructor
    · simpa [chiralBasis_apply, onAxes_axis] using hf (axis i) 0
    · simpa [chiralBasis_apply, onAxes_axis] using hf 0 (axis i)
  refine ⟨ρ, hρ, ?_⟩
  intro σ hσ
  apply LieHom.ext
  intro X
  obtain ⟨⟨v, w⟩, rfl⟩ := chiralBasis.surjective X
  rw [chiralBasis_apply, axis_expansion v, axis_expansion w]
  simp only [map_add, map_smul, (hσ _).1, (hσ _).2, (hρ _).1, (hρ _).2]

end Lift

/-- Interfejs dla obserwabli z czynnikiem +i w komutatorach, np. na przestrzeni
zespolonej dowolnego skończonego wymiaru. Obrazami generatorów są −iPᵢ i −iQᵢ. -/
theorem existsUnique_of_i_brackets {B : Type*} [Ring B] [Algebra ℝ B] [Algebra ℂ B]
    (P Q : Fin 3 → B)
    (hP : ∀ i : Fin 3, ⁅P i, P (i + 1)⁆ = Complex.I • P (i + 2))
    (hQ : ∀ i : Fin 3, ⁅Q i, Q (i + 1)⁆ = Complex.I • Q (i + 2))
    (hPQ : ∀ i j, ⁅P i, Q j⁆ = 0) :
    ∃! ρ : so4 →ₗ⁅ℝ⁆ B, ∀ i,
      ρ (Jplus (axis i)) = -Complex.I • P i ∧ ρ (Jminus (axis i)) = -Complex.I • Q i := by
  apply existsUnique_chiralHom (fun i => -Complex.I • P i) (fun i => -Complex.I • Q i)
  · intro i
    rw [smul_lie, lie_smul, hP, smul_smul, neg_mul_neg, Complex.I_mul_I, smul_smul, neg_one_mul]
  · intro i
    rw [smul_lie, lie_smul, hQ, smul_smul, neg_mul_neg, Complex.I_mul_I, smul_smul, neg_one_mul]
  · intro i j
    rw [smul_lie, lie_smul, hPQ, smul_zero, smul_zero]

/-! ## Tożsamości kwadratowe w reprezentacjach

Mnożenie w tych wzorach jest mnożeniem w zadanej algebrze łącznej B.
Sam nawias Liego daje komutowanie obu chiralności. Warunek równości ich
operatorów Casimira wymaga dodatkowej własności reprezentacji.
-/

section Representations

variable {B : Type*} [Ring B] [Algebra ℝ B]

/-- Iloczyn skalarny trójek operatorów, z zachowaniem kolejności mnożenia. -/
def operatorDot (ρ : so4 →ₗ⁅ℝ⁆ B) (F G : V →ₗ[ℝ] so4) : B :=
  ∑ i : Fin 3, ρ (F (axis i)) * ρ (G (axis i))

/-- Obrazy różnych chiralności komutują w dowolnej reprezentacji. -/
theorem chiral_commute (ρ : so4 →ₗ⁅ℝ⁆ B) (v w : V) :
    ρ (Jplus v) * ρ (Jminus w) = ρ (Jminus w) * ρ (Jplus v) := by
  apply sub_eq_zero.mp
  rw [← Ring.lie_def, ← ρ.map_lie, bracket_mixed, map_zero]

/-- Tożsamość dla pojedynczego kierunku w dowolnej reprezentacji. -/
theorem LA_direction (ρ : so4 →ₗ⁅ℝ⁆ B) (v : V) :
    ρ (L v) * ρ (A v) = ρ (Jplus v) ^ 2 - ρ (Jminus v) ^ 2 := by
  rw [L_eq_J, A_eq_J, map_add, map_sub, add_mul, mul_sub, mul_sub, chiral_commute, sq, sq]
  abel

/-- Różnica obu operatorów Casimira jest dokładnie L·A. -/
theorem LA_eq_casimir_sub (ρ : so4 →ₗ⁅ℝ⁆ B) :
    operatorDot ρ L A = operatorDot ρ Jplus Jplus - operatorDot ρ Jminus Jminus := by
  simp only [operatorDot, LA_direction, sq, Finset.sum_sub_distrib]

/-- Ortogonalność jest równoważna równości obu operatorów Casimira. -/
theorem LA_zero_iff (ρ : so4 →ₗ⁅ℝ⁆ B) :
    operatorDot ρ L A = 0 ↔ operatorDot ρ Jplus Jplus = operatorDot ρ Jminus Jminus := by
  rw [LA_eq_casimir_sub, sub_eq_zero]

/-- Suma L² + A² jest dwukrotnością sumy kwadratów chiralnych. -/
theorem casimir_add (ρ : so4 →ₗ⁅ℝ⁆ B) :
    operatorDot ρ L L + operatorDot ρ A A =
      (2 : ℝ) • (operatorDot ρ Jplus Jplus + operatorDot ρ Jminus Jminus) := by
  simp only [operatorDot, two_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [L_eq_J, A_eq_J, map_add, map_sub, add_mul, sub_mul, mul_add, mul_sub]
  abel

end Representations

/-- Wierna reprezentacja definiująca w rzeczywistych macierzach 4 × 4. -/
def definingRep : so4 →ₗ⁅ℝ⁆ M₄ := (LieAlgebra.Orthogonal.so (Fin 4) ℝ).incl

/-- W reprezentacji definiującej znika nawet iloczyn kierunkowy L(v)A(v). -/
theorem defining_LA_direction (v : V) : (L v).val * (A v).val = 0 := by
  rw [L_val, A_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation] <;> ring

/-- Ortogonalność L·A = 0 w reprezentacji definiującej. -/
theorem defining_LA : operatorDot definingRep L A = 0 :=
  Finset.sum_eq_zero fun i _ => defining_LA_direction (axis i)

/-- Równość obu operatorów Casimira w reprezentacji definiującej. -/
theorem defining_casimir_eq :
    operatorDot definingRep Jplus Jplus = operatorDot definingRep Jminus Jminus :=
  (LA_zero_iff definingRep).mp defining_LA

/-- Współrzędne J₊ jako macierzy obrotu czterowymiarowego. -/
theorem Jplus_val (v : V) :
    (Jplus v).val = rotation ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • v) := by
  rw [Jplus_eq, ← rotation_LA, ← map_smul]
  rfl

/-- Kwadrat generatora J₊ w każdym kierunku. -/
theorem defining_Jplus_sq (v : V) :
    (Jplus v).val ^ 2 = (-(v ⬝ᵥ v) / 4 : ℝ) • (1 : M₄) := by
  rw [Jplus_val, sq, vec3_dotProduct]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation] <;> ring

/-- Taki sam kwadrat generatora J₋. -/
theorem defining_Jminus_sq (v : V) :
    (Jminus v).val ^ 2 = (-(v ⬝ᵥ v) / 4 : ℝ) • (1 : M₄) := by
  have h : (Jplus v).val ^ 2 - (Jminus v).val ^ 2 = 0 :=
    (LA_direction definingRep v).symm.trans (defining_LA_direction v)
  rw [← sub_eq_zero.mp h, defining_Jplus_sq]

/-- Każda oś ma normę euklidesową 1. -/
theorem axis_dot (i : Fin 3) : axis i ⬝ᵥ axis i = 1 := by
  simp [axis]

/-- Oba operatory Casimira w konwencji antyhermitowskiej mają wartość −3/4. -/
theorem defining_casimirs :
    operatorDot definingRep Jplus Jplus = (-3 / 4 : ℝ) • (1 : M₄) ∧
    operatorDot definingRep Jminus Jminus = (-3 / 4 : ℝ) • (1 : M₄) := by
  rw [← defining_casimir_eq, and_self]
  change ∑ i : Fin 3, (Jplus (axis i)).val * (Jplus (axis i)).val = _
  simp only [← sq, defining_Jplus_sq, axis_dot, Fin.sum_univ_three, ← add_smul]
  norm_num

/-- Reprezentacja otrzymana przez projekcję na pierwszy czynnik chiralny. -/
def leftRep : so4 →ₗ⁅ℝ⁆ M₂ :=
  su2Algebra.incl.comp ((LieHom.fst ℝ su2 su2).comp so4Equiv.toLieHom)

/-- W pierwszym czynniku L i A mają ten sam obraz. -/
theorem leftRep_LA (v : V) : leftRep (L v) = spin v ∧ leftRep (A v) = spin v := by
  change (so4Equiv (L v)).1.val = _ ∧ (so4Equiv (A v)).1.val = _
  rw [so4Equiv_L, so4Equiv_A]
  exact ⟨rfl, rfl⟩

/-- Kwadrat generatora spinowego w dowolnym kierunku. -/
theorem spin_sq (v : V) : spin v ^ 2 = (-(v ⬝ᵥ v) / 4 : ℝ) • (1 : M₂) := by
  rw [sq, vec3_dotProduct]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [spin] <;> ring

/-- Po projekcji na jeden czynnik L·A ma wartość −3/4 razy identyczność. -/
theorem leftRep_LA_value : operatorDot leftRep L A = (-3 / 4 : ℝ) • (1 : M₂) := by
  unfold operatorDot
  simp only [(leftRep_LA _).1, (leftRep_LA _).2, ← sq, spin_sq, axis_dot,
    Fin.sum_univ_three, ← add_smul]
  norm_num

/-- Jawny kontrprzykład dla uniwersalności warunku L·A = 0. -/
theorem leftRep_LA_ne : operatorDot leftRep L A ≠ 0 := by
  rw [leftRep_LA_value]
  exact smul_ne_zero (by norm_num) one_ne_zero

/-! ## Konwencja hermitowska w reprezentacji definiującej -/

/-- Zespolona przestrzeń macierzy dla obserwabli hermitowskich. -/
abbrev C₄ := Matrix (Fin 4) (Fin 4) ℂ

/-- Osadzenie macierzy rzeczywistej w zespolonej zachowujące iloczyn. -/
def complexify : M₄ →+* C₄ := Complex.ofRealHom.mapMatrix

/-- Hermitowski odpowiednik rzeczywistego generatora antysymetrycznego. -/
def H (X : so4) : C₄ := Complex.I • complexify X.val

/-- Wszystkie macierze H(X) są hermitowskie. -/
theorem H_hermitian (X : so4) : (H X)ᴴ = H X := by
  have h : (complexify X.val)ᴴ = -complexify X.val := by
    rw [← map_neg, ← (mem_so4 _).mp X.property]
    ext i j : 2
    change star ((X.val j i : ℝ) : ℂ) = _
    simp [complexify]
  rw [H, conjTranspose_smul, h, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]

/-- Iloczyn dwóch generatorów hermitowskich wprowadza czynnik i² = −1. -/
theorem H_mul (X Y : so4) : H X * H Y = -complexify (X.val * Y.val) := by
  rw [H, H, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, map_mul]

/-- Ogólne przejście od komutatorów rzeczywistych do hermitowskich z czynnikiem +i. -/
theorem H_bracket (X Y : so4) : ⁅H X, H Y⁆ = Complex.I • H ⁅X, Y⁆ := by
  rw [Ring.lie_def, H_mul, H_mul]
  change _ = Complex.I • Complex.I • complexify (X.val * Y.val - Y.val * X.val)
  rw [map_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- Relacje hermitowskie L,A we wszystkich kierunkach, łącznie z przeciwną orientacją. -/
theorem H_brackets (v w : V) :
    ⁅H (L v), H (L w)⁆ = Complex.I • H (L (v ⨯₃ w)) ∧
    ⁅H (L v), H (A w)⁆ = Complex.I • H (A (v ⨯₃ w)) ∧
    ⁅H (A v), H (A w)⁆ = Complex.I • H (L (v ⨯₃ w)) := by
  simp only [H_bracket, bracket_LL, bracket_LA, bracket_AA, and_self]

/-- Ta sama zmiana konwencji dla iloczynu skalarnego dwóch trójek generatorów. -/
theorem H_dot (F G : V →ₗ[ℝ] so4) :
    (∑ i : Fin 3, H (F (axis i)) * H (G (axis i))) =
      -complexify (operatorDot definingRep F G) := by
  simp only [H_mul, Finset.sum_neg_distrib, operatorDot, map_sum]
  rfl

/-- Wersja hermitowska ortogonalności L·A = 0. -/
theorem H_LA : ∑ i : Fin 3, H (L (axis i)) * H (A (axis i)) = 0 := by
  rw [H_dot, defining_LA, map_zero, neg_zero]

/-- Wartość obu kwadratów chiralnych po zmianie konwencji to +3/4. -/
theorem H_casimirs :
    (∑ i : Fin 3, H (Jplus (axis i)) ^ 2) = (3 / 4 : ℂ) • (1 : C₄) ∧
    (∑ i : Fin 3, H (Jminus (axis i)) ^ 2) = (3 / 4 : ℂ) • (1 : C₄) := by
  simp only [sq, H_dot, defining_casimirs.1, defining_casimirs.2, and_self]
  ext i j : 2
  by_cases hij : i = j <;> simp [complexify, hij]
  ring

/-! ## Działanie na rzeczywistej sferze z modułu Focka -/

/-- Każdy generator daje pole prostopadłe do promienia, również poza sferą. -/
theorem rotation_tangent (X : so4) (x : Fin 4 → ℝ) : x ⬝ᵥ X.val *ᵥ x = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec X.val x x
  rw [(mem_so4 _).mp X.property, neg_mulVec, dotProduct_neg] at h
  linarith

/-- Jawny generator obrotu z pary wektorów w ℝ⁴. -/
def planeRotation (x y : Fin 4 → ℝ) : so4 :=
  ⟨vecMulVec y x - vecMulVec x y, (mem_so4 _).mpr (by
    rw [transpose_sub, transpose_vecMulVec, transpose_vecMulVec, neg_sub])⟩

/-- Na sferze jednostkowej wszystkie wektory styczne otrzymujemy z so(4).
Świadkiem jest macierz yxᵀ − xyᵀ. -/
theorem sphere_tangent_iff {x : Fin 4 → ℝ} (hx : Sphere3 x) (y : Fin 4 → ℝ) :
    x ⬝ᵥ y = 0 ↔ ∃ X : so4, X.val *ᵥ x = y := by
  constructor
  · intro h
    have hu : x ⬝ᵥ x = 1 := by simpa only [Sphere3, dotProduct, sq] using hx
    refine ⟨planeRotation x y, ?_⟩
    change (vecMulVec y x - vecMulVec x y) *ᵥ x = y
    rw [sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hu, dotProduct_comm y x, h]
    simp
  · rintro ⟨X, rfl⟩
    exact rotation_tangent X x

/-- Dokładne spięcie z rzutem Focka z 31B dla każdej dodatniej skali p₀. -/
theorem fock_tangent_iff (p : ℝ × ℝ × ℝ) {p₀ : ℝ} (hp : 0 < p₀) (y : Fin 4 → ℝ) :
    fockForward p p₀ ⬝ᵥ y = 0 ↔ ∃ X : so4, X.val *ᵥ fockForward p p₀ = y :=
  sphere_tangent_iff (fockForward_onS3 p hp) y

end SeedCore.L5_SO4Lie
end

namespace SeedCore.L5_SO4Lie

/-! ## Audyt zależności -/

#print axioms V
#print axioms M₄
#print axioms M₂
#print axioms so4
#print axioms mem_so4
#print axioms su2Algebra
#print axioms su2
#print axioms mem_su2
#print axioms mem_su2_iff_hermitian
#print axioms rotation
#print axioms rotation_mem
#print axioms readRotation
#print axioms rotation_read
#print axioms rotationEquiv
#print axioms spin
#print axioms spin_mem
#print axioms readSpin
#print axioms spin_read
#print axioms spinEquiv
#print axioms rotation_bracket
#print axioms spin_bracket
#print axioms chiralCoords
#print axioms chiralLinear
#print axioms chiralLinear_rotation
#print axioms chiralLinear_bracket
#print axioms so4Equiv
#print axioms so4Equiv_rotation
#print axioms so4Equiv_symm
#print axioms finrank_so4
#print axioms finrank_su2
#print axioms L
#print axioms A
#print axioms Jplus
#print axioms Jminus
#print axioms L_val
#print axioms A_val
#print axioms rotation_LA
#print axioms Jplus_eq
#print axioms Jminus_eq
#print axioms so4Equiv_L
#print axioms so4Equiv_A
#print axioms so4Equiv_Jplus
#print axioms so4Equiv_Jminus
#print axioms L_eq_J
#print axioms A_eq_J
#print axioms bracket_LL
#print axioms bracket_LA
#print axioms bracket_AL
#print axioms bracket_AA
#print axioms bracket_Jplus
#print axioms bracket_Jminus
#print axioms bracket_mixed
#print axioms axis
#print axioms axis_cycle
#print axioms cyclic_brackets
#print axioms spin_axis_pauli
#print axioms chiralBasis
#print axioms chiralBasis_apply
#print axioms chiralBasis_bracket
#print axioms axis_expansion
#print axioms onAxes
#print axioms onAxes_axis
#print axioms onAxes_bracket
#print axioms onAxes_mixed
#print axioms existsUnique_chiralHom
#print axioms existsUnique_of_i_brackets
#print axioms operatorDot
#print axioms chiral_commute
#print axioms LA_direction
#print axioms LA_eq_casimir_sub
#print axioms LA_zero_iff
#print axioms casimir_add
#print axioms definingRep
#print axioms defining_LA_direction
#print axioms defining_LA
#print axioms defining_casimir_eq
#print axioms Jplus_val
#print axioms defining_Jplus_sq
#print axioms defining_Jminus_sq
#print axioms axis_dot
#print axioms defining_casimirs
#print axioms leftRep
#print axioms leftRep_LA
#print axioms spin_sq
#print axioms leftRep_LA_value
#print axioms leftRep_LA_ne
#print axioms C₄
#print axioms complexify
#print axioms H
#print axioms H_hermitian
#print axioms H_mul
#print axioms H_bracket
#print axioms H_brackets
#print axioms H_dot
#print axioms H_LA
#print axioms H_casimirs
#print axioms rotation_tangent
#print axioms planeRotation
#print axioms sphere_tangent_iff
#print axioms fock_tangent_iff

end SeedCore.L5_SO4Lie
