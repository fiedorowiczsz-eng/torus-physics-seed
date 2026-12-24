import SeedCore.L1_GeometricExtremaToClock
import SeedCore.L2_Memory240
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Fala 31A · Nieparzyste osie i minimalna liczba arkuszy

* R52. Długości wyznaczone przez pełny rozkład cyklu ograniczają barwienia.
  Osobny wynik o próbkach Q wymaga danych o stanie i o kroku.
* R76. Na skończonej grupie dwa nieparzyste okresy wykluczają pole gwiazd
  przy stałym wyborze trzech dodatnich kroków. Maksymalna suma kwadratów
  cięciw wymusza zerowy środek ciężkości. Sam ten warunek wystarcza do
  przeszkody. Pojedyncza gwiazda ani cztery chwile nie podlegają temu zakazowi.
* R77. Do pokrycia bazy 3 × 4 × 5 komutującymi przesunięciami potrzeba
  przynajmniej czterech punktów w każdym włóknie dla gwiazd foremnych.
  Rozpatrujemy orbitę jednego punktu i iloraz przez jego stabilizator.
  Konstrukcja używa cyklicznej grupy ℤ₄. Jest to przypisanie kierunków,
  bez prawa ewolucji czy założenia o niezależnym zapisie pamięci.

Zachowujemy współrzędne kierunku (X, Im C, Re C) i kwadrat cięciwy `d2` z L1.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L2_OddAxisObstructionAndSheets

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry (direction iterate_Q ray_iff_phase)
open SeedCore.L1_Clock12_60 (phaseStep)
open SeedCore.L1_GeometricExtremaToClock
open SeedCore.L1_GeometricExtremaToClock.Channels
open Function (Periodic Antiperiodic)

section Channels

variable {n : ℕ} {ι : Type} {A : ι → Type} {a : ∀ i, ZMod n → A i}

/-! ## R52. Szachownica na kanałach jednego cyklu -/

/-- R52. Jedynym możliwym parzystym kanałem jest potęga liczby 2. -/
theorem even_side_prime (p : Factors n) (hp : 2 ∣ side p) : p.val = 2 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors p.property)).mp
    (Nat.prime_two.dvd_of_dvd_pow hp)).symm

/-- R52. W dowolnym pełnym rozkładzie dwa kanały parzystej długości są tym samym kanałem. -/
theorem one_even (hn : n ≠ 0) (c : Complete a) {i j : ι}
    (hi : 2 ∣ side (labelingEquiv hn c i)) (hj : 2 ∣ side (labelingEquiv hn c j)) : i = j :=
  (labelingEquiv hn c).injective (Subtype.ext
    ((even_side_prime _ hi).trans (even_side_prime _ hj).symm))

variable {G : Type} [AddCommGroup G]

/-- Po k odwróceniach koloru przyrost jest resztą k modulo 2. -/
theorem checker_steps (f : G → ZMod 2) (t : G) (h : ∀ x, f (x + t) = f x + 1)
    (k : ℕ) (x : G) : f (x + k • t) = f x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ← add_assoc, h, ih, Nat.cast_succ, add_assoc]

/-- R52. Każdy dodatni lub zerowy okres kroku odwracającego kolor jest parzysty. -/
theorem checker_even (f : G → ZMod 2) (t : G) (h : ∀ x, f (x + t) = f x + 1)
    {k : ℕ} (ht : k • t = 0) : 2 ∣ k := by
  have hh := checker_steps f t h k 0
  rw [ht, add_zero] at hh
  exact (ZMod.natCast_eq_zero_iff k 2).mp (add_left_cancel (hh.symm.trans (add_zero _).symm))

/-- R52. Już dwa różne kanały uniemożliwiają wspólne odwracanie koloru.
Warunek obejmuje w szczególności trzy osie. Nie nakładamy go na wydłużone osie Box240. -/
theorem no_checker [Nontrivial ι] (hn : n ≠ 0) (c : Complete a)
    (s : ι → G) (period : ∀ i, side (labelingEquiv hn c i) • s i = 0) :
    ¬ ∃ f : G → ZMod 2, ∀ i x, f (x + s i) = f x + 1 := by
  rintro ⟨f, hf⟩
  obtain ⟨i, j, hne⟩ := exists_pair_ne ι
  exact hne (one_even hn c (checker_even f _ (hf i) (period i))
    (checker_even f _ (hf j) (period j)))

/-- R52. Kroki o różnej parzystości dają sprzeczne kolory w tym samym punkcie cyklu. -/
theorem mixed_steps {N : ℕ} (a b : ℕ) (hab : (a : ZMod 2) ≠ (b : ZMod 2))
    (f : ZMod N → ZMod 2) (ha : ∀ x, f (x + a) = f x + 1)
    (hb : ∀ x, f (x + b) = f x + 1) : False := by
  have h₁ := checker_steps f _ ha b 0
  have h₂ := checker_steps f _ hb a 0
  rw [nsmul_eq_mul, mul_comm] at h₁
  rw [nsmul_eq_mul] at h₂
  exact hab (add_left_cancel (h₂.symm.trans h₁))

/-! ### R52. Osobna przeszkoda lokalna dla surowych próbek Q -/

/-- Skok o jedną działkę kanału długości `side p` w cyklu n. -/
def stride (p : Factors n) : ℕ := n / side p

/-- Próbka po k krokach Q o kącie π/n. -/
def sample (n : ℕ) (u : SeedPair) (k : ℕ) : SeedPair := (Q (Real.pi / n))^[k] u

theorem stride_mul_side (p : Factors n) : stride p * side p = n :=
  Nat.div_mul_cancel (Nat.ordProj_dvd n p.val)

theorem stride_return (p : Factors n) : side p • (stride p : ZMod n) = 0 := by
  rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_comm, stride_mul_side, ZMod.natCast_self]

theorem sample_C (n : ℕ) (u : SeedPair) (k : ℕ) :
    blochC (sample n u k) = phaseStep (Real.pi / n) ^ k * blochC u := by
  induction k with
  | zero => simp [sample]
  | succ k ih =>
    unfold sample at *
    rw [Function.iterate_succ_apply', Q_advances_blochC, ih, pow_succ' (phaseStep _), mul_assoc]
    rfl

/-- Przy dodatnim N zamiana amplitud z dowolnym wspólnym mnożnikiem
po zachowaniu N wymaga fazy jednostkowej i odwraca wskazówkę. -/
theorem swapped_C (u v : SeedPair) (hu : 0 < normSq u) (hv : normSq v = normSq u)
    (z : ℂ) (h : v = z • u.swap) : blochC v = -blochC u := by
  have hn : ‖z‖ ^ 2 * normSq u = normSq u := by
    calc
      _ = normSq (z • u.swap) := by
        simp only [normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul,
          Prod.fst_swap, Prod.snd_swap]
        ring
      _ = normSq u := h ▸ hv
  have hz : ‖z‖ = 1 := by
    have e : ‖z‖ ^ 2 = 1 := mul_right_cancel₀ hu.ne' (hn.trans (one_mul _).symm)
    nlinarith [norm_nonneg z]
  have hs := (ray_iff_phase u.swap v).mpr ⟨z, hz, h⟩
  have hc : blochC v = blochC u.swap := congrArg Prod.snd hs.symm
  rw [hc]
  simp only [blochC, Prod.fst_swap, Prod.snd_swap, star_sub]
  ring

/-- R52. Dla X = 0, N > 0 i długości osi większej niż 2 surowy krok Q
nie zamienia amplitud nawet z dokładnością do wspólnego mnożnika zespolonego. -/
theorem no_local_board (hn : n ≠ 0) (p : Factors n) (hs : 2 < side p)
    (u : SeedPair) (hu : 0 < normSq u) (hx : blochX u = 0) (z : ℂ) :
    sample n u (stride p) ≠ z • u.swap := by
  intro eq
  have hv : normSq (sample n u (stride p)) = normSq u := by
    rw [sample, iterate_Q, Q_preserves_normSq]
  have hc : blochC u ≠ 0 := by
    intro h
    have hr := bloch_radius_identity u
    rw [hx, h, norm_zero] at hr
    nlinarith
  have e := swapped_C u _ hu hv z eq
  rw [sample_C, ← neg_one_mul (blochC u)] at e
  have em := mul_right_cancel₀ hc e
  have hp : phaseStep (Real.pi / n) ^ (stride p * 2) = 1 := by
    rw [pow_mul, em]
    norm_num
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [sampled_order hn] at hd
  have hk : 0 < stride p := Nat.pos_of_ne_zero (fun e0 => hn (by
    simpa [e0] using (stride_mul_side p).symm))
  have hs' : stride p * side p ∣ stride p * 2 := (stride_mul_side p).symm ▸ hd
  exact (not_le_of_gt hs) (Nat.le_of_dvd (by decide) (Nat.dvd_of_mul_dvd_mul_left hk hs'))

end Channels

/-! ## R76. Środek ciężkości i sześć cięciw -/

/-- Kierunek w kolejności (X, Im C, Re C) przyjętej w L0. -/
abbrev Point := ℝ × ℝ × ℝ

/-- Kwadrat normy euklidesowej w trzech współrzędnych. -/
def norm3 (v : Point) : ℝ := v.1^2 + v.2.1^2 + v.2.2^2

/-- Suma kwadratów sześciu cięciw, każda para liczona raz. -/
def edgeSum (x y z w : Point) : ℝ :=
  d2 x y + d2 x z + d2 x w + d2 y z + d2 y w + d2 z w

/-- Wszystkie sześć warunków foremności dla promienia jednostkowego. -/
def sixEdges (x y z w : Point) : Prop :=
  d2 x y = 8/3 ∧ d2 x z = 8/3 ∧ d2 x w = 8/3 ∧ d2 y z = 8/3 ∧
  d2 y w = 8/3 ∧ d2 z w = 8/3

theorem norm3_direction (u : SeedPair) : norm3 (direction u) = normSq u ^ 2 := by
  have hr := bloch_radius_identity u
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hr
  simp only [norm3, direction]
  linarith

theorem norm3_eq_zero {v : Point} (h : norm3 v = 0) : v = 0 := by
  unfold norm3 at h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change v.1 = 0
    nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]
  · change v.2.1 = 0
    nlinarith [sq_nonneg v.1, sq_nonneg v.2.2]
  · change v.2.2 = 0
    nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]

/-- R76. Deficyt sumy kwadratów cięciw jest kwadratem normy sumy wektorów. -/
theorem edgeSum_identity (x y z w : Point) :
    edgeSum x y z w + norm3 (x + y + z + w) =
      4 * (norm3 x + norm3 y + norm3 z + norm3 w) := by
  simp only [edgeSum, d2, norm3, Prod.fst_add, Prod.snd_add]
  ring

/-- R76. Suma sześciu kwadratów cięciw na sferze jednostkowej nie przekracza 16. -/
theorem edgeSum_le {x y z w : Point} (hx : norm3 x = 1) (hy : norm3 y = 1)
    (hz : norm3 z = 1) (hw : norm3 w = 1) : edgeSum x y z w ≤ 16 := by
  have h := edgeSum_identity x y z w
  rw [hx, hy, hz, hw] at h
  have hn : 0 ≤ norm3 (x + y + z + w) := by
    unfold norm3
    positivity
  linarith

theorem sixEdges.edgeSum_eq {x y z w : Point} (h : sixEdges x y z w) :
    edgeSum x y z w = 16 := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  norm_num [edgeSum, a, b, c, d, e, f]

theorem d2_ne {v w : Point} (h : d2 v w = 8/3) : v ≠ w := by
  rintro rfl
  norm_num [d2] at h

/-- R76. Cztery wektory jednostkowe mają sumę kwadratów cięciw 16 dokładnie
wtedy, gdy się sumują do zera. Nie wymagamy równości poszczególnych cięciw. -/
theorem edgeSum_eq_iff {x y z w : Point} (hx : norm3 x = 1) (hy : norm3 y = 1)
    (hz : norm3 z = 1) (hw : norm3 w = 1) :
    edgeSum x y z w = 16 ↔ x + y + z + w = 0 := by
  have h := edgeSum_identity x y z w
  rw [hx, hy, hz, hw] at h
  constructor
  · intro he
    exact norm3_eq_zero (by linarith)
  · intro hs
    rw [hs, show norm3 0 = 0 by norm_num [norm3]] at h
    linarith

section Translations

variable {G : Type} [AddCommGroup G]

/-- Suma po środku i trzech dodatnich sąsiadach. -/
def starSum {V : Type} [Add V] (a b c : G) (f : G → V) (i : G) : V :=
  f i + f (i + a) + f (i + b) + f (i + c)

/-- Operator I + Tₐ dla skalarnej składowej pola. -/
def symShift (a : G) (f : G → ℝ) (i : G) : ℝ := f i + f (i + a)

/-- Słaby warunek separacji. Przy zerowym środku ciężkości w każdym węźle
żaden z trzech kroków nie może zachowywać całego pola. Wystarczy po jednym
świadku rozróżnienia dla każdej osi. -/
def separatedStar (u : G → Point) (a b c : G) : Prop :=
  (∀ i, starSum a b c u i = 0) ∧ ¬ Periodic u a ∧ ¬ Periodic u b ∧ ¬ Periodic u c

/-- R77. Każde pole foremnych gwiazd jednostkowych spełnia warunek separacji. -/
theorem separated_of_sixEdges (u : G → Point) (a b c : G) (unit : ∀ i, norm3 (u i) = 1)
    (h : ∀ i, sixEdges (u i) (u (i+a)) (u (i+b)) (u (i+c))) :
    separatedStar u a b c := by
  refine ⟨fun i => (edgeSum_eq_iff (unit i) (unit _) (unit _) (unit _)).mp (h i).edgeSum_eq,
    fun p => d2_ne (h 0).1 (p 0).symm, fun p => d2_ne (h 0).2.1 (p 0).symm,
    fun p => d2_ne (h 0).2.2.1 (p 0).symm⟩

/-! ### Sprzężenie i faktoryzacja sumy po gwieździe -/

/-- Na grupie skończonej przesunięcie pod sumą przechodzi na drugi czynnik
ze znakiem przeciwnym. -/
theorem shift_adjoint [Fintype G] (f g : G → ℝ) (t : G) :
    ∑ i, f (i+t) * g i = ∑ i, f i * g (i + -t) := by
  have h := Equiv.sum_comp (Equiv.addRight t) (fun i => f i * g (i + -t))
  change (∑ i, f (i+t) * g (i+t + -t)) = _ at h
  simpa only [add_assoc, add_neg_cancel, add_zero] using h

theorem star_adjoint [Fintype G] (f g : G → ℝ) (a b c : G) :
    ∑ i, starSum a b c f i * g i = ∑ i, f i * starSum (-a) (-b) (-c) g i := by
  simp only [starSum, add_mul, mul_add, Finset.sum_add_distrib, shift_adjoint f g]

/-- R76. Zerowanie sumy w każdym węźle wymusza też zerowanie dla kroków
przeciwnych. Dowód sumuje kwadraty i korzysta z komutacji przesunięć. -/
theorem reverse_star [Fintype G] (f : G → ℝ) (a b c : G)
    (h : ∀ i, starSum a b c f i = 0) (i : G) : starSum (-a) (-b) (-c) f i = 0 := by
  have hs (j : G) : starSum a b c (starSum (-a) (-b) (-c) f) j = 0 := by
    unfold starSum at *
    rw [add_right_comm j a (-a), add_right_comm j a (-b), add_right_comm j a (-c),
      add_right_comm j b (-a), add_right_comm j b (-b), add_right_comm j b (-c),
      add_right_comm j c (-a), add_right_comm j c (-b), add_right_comm j c (-c)]
    linarith only [h j, h (j + -a), h (j + -b), h (j + -c)]
  have he := (star_adjoint (starSum (-a) (-b) (-c) f) f a b c).symm
  simp only [hs, zero_mul, Finset.sum_const_zero] at he
  exact eq_zero_of_mul_self_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (starSum (-a) (-b) (-c) f j))).mp he i (Finset.mem_univ _))

/-- R76. Osiem naroży sześcianu dzieli się na gwiazdę dodatnią i przesuniętą
gwiazdę ujemną. Stąd (I + Tₐ)(I + T𝚌)(I + Tᵦ) f = 0. -/
theorem cube_zero [Fintype G] (f : G → ℝ) (a b c : G)
    (h : ∀ i, starSum a b c f i = 0) (i : G) :
    symShift a (symShift c (symShift b f)) i = 0 := by
  have he := reverse_star f a b c h (i + a + c + b)
  unfold starSum at he h
  rw [show i + a + c + b + -a = i + c + b by abel,
    show i + a + c + b + -b = i + a + c by abel,
    show i + a + c + b + -c = i + a + b by abel] at he
  unfold symShift
  linarith only [he, h i]

/-- Na cyklu nieparzystym antyperiodyczność zeruje każdą składową. -/
theorem odd_cancel (f : G → ℝ) (a : G) {n : ℕ} (hn : Odd n) (ha : n • a = 0)
    (h : ∀ i, symShift a f i = 0) (i : G) : f i = 0 := by
  have hp : Antiperiodic f a := by
    intro j
    have e := h j
    unfold symShift at e
    linarith
  obtain ⟨k, rfl⟩ := hn
  have e := hp.odd_nsmul_antiperiodic k i
  rw [ha, add_zero] at e
  linarith

/-- R76. Dwa kroki o nieparzystych okresach zerują każde rozwiązanie skalarne.
Najpierw kasujemy dwa czynniki w tożsamości sześcianu, następnie różnicę osi. -/
theorem odd_axes_zero [Fintype G] (f : G → ℝ) (a b c : G)
    (h : ∀ i, starSum a b c f i = 0) (n m : ℕ) (hn : Odd n) (hm : Odd m)
    (ha : n • a = 0) (hc : m • c = 0) : ∀ i, f i = 0 := by
  have hb := odd_cancel (symShift b f) c hm hc
    (odd_cancel _ a hn ha (cube_zero f a b c h))
  have hd : (n * m) • (c - a) = 0 := by
    rw [nsmul_sub, mul_smul, hc, smul_zero, Nat.mul_comm, mul_smul, ha, smul_zero, sub_zero]
  apply odd_cancel f (c - a) (hn.mul hm) hd
  intro i
  have hs := h (i - a)
  have he := hb (i - a)
  unfold starSum at hs
  unfold symShift at he ⊢
  rw [sub_add_cancel, show i - a + c = i + (c - a) by abel] at hs
  linarith only [hs, he]

theorem star_components (u : G → Point) (a b c : G) (h : ∀ i, starSum a b c u i = 0) :
    (∀ i, starSum a b c (fun j => (u j).1) i = 0) ∧
    (∀ i, starSum a b c (fun j => (u j).2.1) i = 0) ∧
    (∀ i, starSum a b c (fun j => (u j).2.2) i = 0) :=
  ⟨fun i => congrArg Prod.fst (h i), fun i => congrArg (fun v : Point => v.2.1) (h i),
    fun i => congrArg (fun v : Point => v.2.2) (h i)⟩

/-- R76. Wektorowa wersja zerowania nie wymaga żadnej normalizacji pola. -/
theorem odd_axes_field_zero [Fintype G] (a b c : G) (n m : ℕ) (hn : Odd n) (hm : Odd m)
    (ha : n • a = 0) (hc : m • c = 0) (u : G → Point) (h : ∀ i, starSum a b c u i = 0)
    (i : G) : u i = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := star_components u a b c h
  exact Prod.ext (odd_axes_zero _ a b c h₁ n m hn hm ha hc i)
    (Prod.ext (odd_axes_zero _ a b c h₂ n m hn hm ha hc i)
      (odd_axes_zero _ a b c h₃ n m hn hm ha hc i))

/-- R76. Dwa nieparzyste okresy wykluczają osiąganie sumy 16 na całej grupie
przez wektory jednostkowe. W szczególności wykluczają gwiazdy foremne. -/
theorem impossible_tetra_field [Fintype G] (a b c : G) (n m : ℕ) (hn : Odd n) (hm : Odd m)
    (ha : n • a = 0) (hc : m • c = 0) (u : G → Point) (unit : ∀ i, norm3 (u i) = 1) :
    ¬ ∀ i, edgeSum (u i) (u (i+a)) (u (i+b)) (u (i+c)) = 16 := by
  intro h
  have hz := odd_axes_field_zero a b c n m hn hm ha hc u
    (fun i => (edgeSum_eq_iff (unit i) (unit _) (unit _) (unit _)).mp (h i)) 0
  have hu := unit 0
  rw [hz] at hu
  norm_num [norm3] at hu

/-- R76. Na zegarze 60 kroki 20 i 12 mają odpowiednio okresy 3 i 5.
Zakaz dotyczy jednoczesnego osiągnięcia maksimum we wszystkich 60 węzłach. -/
theorem no_60_star (u : ZMod 60 → Point) (unit : ∀ i, norm3 (u i) = 1) :
    ¬ ∀ i, edgeSum (u i) (u (i+20)) (u (i+15)) (u (i+12)) = 16 :=
  impossible_tetra_field 20 15 12 3 5 (by decide) (by decide) (by decide) (by decide) u unit

/-- R52, R76. W dowolnej pełnej rodzinie trzech kanałów istnieją dwie osie
nieparzyste. Ich położenia w uporządkowanej trójce nie trzeba wskazywać z góry. -/
theorem no_channel_star [Fintype G] {n : ℕ} {Y : Fin 3 → Type}
    {a : ∀ i, ZMod n → Y i} (hn : n ≠ 0) (c : Complete a) (s : Fin 3 → G)
    (period : ∀ i, side (labelingEquiv hn c i) • s i = 0)
    (u : G → Point) (unit : ∀ i, norm3 (u i) = 1) :
    ¬ ∀ i, edgeSum (u i) (u (i+s 0)) (u (i+s 1)) (u (i+s 2)) = 16 := by
  intro h
  let m := fun i => side (labelingEquiv hn c i)
  have odd (i j : Fin 3) (he : 2 ∣ m i) (ne : i ≠ j) : Odd (m j) :=
    Nat.not_even_iff_odd.mp (fun h' => ne (one_even hn c he (even_iff_two_dvd.mp h')))
  have hs (i : G) : starSum (s 0) (s 1) (s 2) u i = 0 :=
    (edgeSum_eq_iff (unit i) (unit _) (unit _) (unit _)).mp (h i)
  have zero (i j k : Fin 3) (hi : Odd (m i)) (hk : Odd (m k))
      (sum : ∀ x, starSum (s i) (s j) (s k) u x = 0) : False := by
    have hz := odd_axes_field_zero _ _ _ _ _ hi hk (period i) (period k) u sum 0
    have hu := unit 0
    rw [hz] at hu
    norm_num [norm3] at hu
  by_cases h₀ : 2 ∣ m 0
  · apply zero 1 0 2 (odd 0 1 h₀ (by decide)) (odd 0 2 h₀ (by decide))
    intro i
    unfold starSum
    rw [add_right_comm (u i)]
    exact hs i
  have o₀ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h₀)
  by_cases h₂ : 2 ∣ m 2
  · apply zero 0 2 1 o₀ (odd 2 1 h₂ (by decide))
    intro i
    unfold starSum
    rw [add_right_comm (u i + _)]
    exact hs i
  exact zero 0 1 2 o₀ (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h₂)) hs

/-! ## R77. Okresy pól na grupach abelowych -/

/-- Jeśli r i s są względnie pierwsze, to okresy rb i sb dają okres b. -/
theorem coprime_period {V : Type} (f : G → V) (b : G) (r s : ℕ) (hrs : r.Coprime s)
    (hr : Periodic f (r • b)) (hs : Periodic f (s • b)) : Periodic f b := by
  obtain ⟨k, l, e⟩ := hrs.isCoprime
  rw [← Nat.cast_smul_eq_nsmul ℤ r] at hr
  rw [← Nat.cast_smul_eq_nsmul ℤ s] at hs
  have hp := (hr.zsmul k).add_period (hs.zsmul l)
  rw [← mul_smul, ← mul_smul, ← add_smul, e, one_smul] at hp
  exact hp

/-- R77. Dodatnia i odwrócona gwiazda mają wspólne dwa wierzchołki.
Ich odjęcie daje okres a+c−b dla sumy na parze o kroku b. -/
theorem pair_period [Fintype G] (f : G → ℝ) (a b c : G)
    (h : ∀ i, starSum a b c f i = 0) : Periodic (symShift b f) (a+c-b) := by
  intro i
  have he := reverse_star f a b c h (i + a + c)
  unfold starSum at he h
  rw [show i + a + c + -a = i + c by abel, show i + a + c + -c = i + a by abel,
    show i + a + c + -b = i + (a+c-b) by abel] at he
  unfold symShift
  rw [show i + (a+c-b) + b = i + a + c by abel]
  linarith only [he, h i]

/-- R77. Względnie pierwsze okresy b oraz a+c wymuszają niezmienniczość
każdego rozwiązania skalarnego przy podwójnym kroku b. -/
theorem twice_constant [Fintype G] (f : G → ℝ) (a b c : G)
    (h : ∀ i, starSum a b c f i = 0) (r s : ℕ) (hrs : r.Coprime s)
    (hr : r • b = 0) (hs : s • (a+c) = 0) : Periodic f (2 • b) := by
  have hp := ((pair_period f a b c h).nsmul s).neg
  rw [nsmul_sub, hs, zero_sub, neg_neg] at hp
  have hq : Periodic (symShift b f) (r • b) := by
    intro i
    rw [hr, add_zero]
  intro i
  have e := coprime_period _ b r s hrs hq hp i
  unfold symShift at e
  rw [two_nsmul, ← add_assoc]
  linarith only [e]

/-- R77. Nieparzysty okres różnicy c−a usuwa także zmianę znaku przy jednym
kroku b. Hipotezy dotyczą okresów grupowych, bez założeń o wartościach pola. -/
theorem odd_difference_constant [Fintype G] (f : G → ℝ) (a b c : G)
    (h : ∀ i, starSum a b c f i = 0) (r s : ℕ) (hrs : r.Coprime s)
    (hr : r • b = 0) (hs : s • (a+c) = 0) (hd : s • (c-a) = 0) (odd : Odd s) :
    Periodic f b := by
  have p := twice_constant f a b c h r s hrs hr hs
  let g : G → ℝ := fun i => f (i+b) - f i
  have z (i : G) : symShift (c-a) g i = 0 := by
    have h₁ := h (i-a)
    have h₂ := h (i-a+b)
    have h₃ := p (i-a)
    unfold starSum at h₁ h₂
    rw [two_nsmul, ← add_assoc] at h₃
    rw [sub_add_cancel, show i-a+c = i+(c-a) by abel] at h₁
    rw [show i-a+b+a = i+b by abel, show i-a+b+c = i+(c-a)+b by abel] at h₂
    unfold symShift g
    linarith only [h₁, h₂, h₃]
  exact fun i => sub_eq_zero.mp (odd_cancel g _ odd hd z i)

/-- Wspólny okres rozwiązań skalarnych jest okresem pola kierunków. -/
theorem field_period (u : G → Point) (a b c t : G) (h : ∀ i, starSum a b c u i = 0)
    (period : ∀ f : G → ℝ, (∀ i, starSum a b c f i = 0) → Periodic f t) :
    Periodic u t := by
  obtain ⟨h₁, h₂, h₃⟩ := star_components u a b c h
  exact fun i => Prod.ext (period _ h₁ i) (Prod.ext (period _ h₂ i) (period _ h₃ i))

theorem double_return (x d : G) {n : ℕ} (hd : d+d = 0)
    (hx : n • x = 0 ∨ n • x = d) : (2*n) • x = 0 := by
  rw [mul_smul, two_nsmul]
  rcases hx with h | h <;> simp only [h, hd, add_zero]

theorem sum_return (x y : G) {r s : ℕ} (hx : r • x = 0) (hy : s • y = 0) :
    (r*s) • (x+y) = 0 := by
  rw [nsmul_add, mul_smul, mul_smul, hy, smul_zero, ← mul_smul, Nat.mul_comm, mul_smul,
    hx, smul_zero, add_zero]

/-- Gdy sam krok b ma nieparzysty okres r, jego dwukrotna niezmienniczość
i powrót po r krokach dają niezmienniczość przy jednym kroku. -/
theorem odd_step_constant [Fintype G] (u : G → Point) (a b c : G)
    (h : ∀ i, starSum a b c u i = 0) (r s : ℕ) (hrs : r.Coprime s)
    (odd : Odd r) (hr : r • b = 0) (hs : s • (a+c) = 0) : Periodic u b := by
  have p := field_period u a b c (2 • b) h
    (fun f hf => twice_constant f a b c hf r s hrs hr hs)
  exact coprime_period u b r 2 (Nat.coprime_two_right.mpr odd)
    (by intro i; rw [hr, add_zero]) p

/-- R77. Na dwóch arkuszach wszystkie trzy powroty są zerem lub tym samym
elementem d o 2d = 0. Jeżeli 3a albo 5c jest zerem, zanika rozróżnienie
na tej osi. Jeśli oba są równe d, znika rozróżnienie wzdłuż b. -/
theorem two_sheet_obstruction [Fintype G] (a b c d : G) (hd : d+d = 0)
    (ha : 3 • a = 0 ∨ 3 • a = d) (hb : 4 • b = 0 ∨ 4 • b = d)
    (hc : 5 • c = 0 ∨ 5 • c = d) (u : G → Point) : ¬ separatedStar u a b c := by
  rintro ⟨h, na, nb, nc⟩
  have ra := double_return _ _ hd ha
  have rb := double_return _ _ hd hb
  have rc := double_return _ _ hd hc
  rcases ha with ha | ha
  · apply na
    apply odd_step_constant u b a c _ 3 80 (by decide) (by decide) ha (sum_return b c rb rc)
    intro i
    unfold starSum
    rw [add_right_comm (u i)]
    exact h i
  rcases hc with hc | hc
  · apply nc
    apply odd_step_constant u a c b _ 5 48 (by decide) (by decide) hc (sum_return a b ra rb)
    intro i
    unfold starSum
    rw [add_right_comm (u i + _)]
    exact h i
  have a15 : 15 • a = d := by
    rw [show 15 = 5 * 3 by decide, mul_smul, ha, show 5 = 2 * 2 + 1 by decide,
      add_smul, mul_smul, two_nsmul d, hd, smul_zero, one_smul, zero_add]
  have c15 : 15 • c = d := by
    rw [show 15 = 3 * 5 by decide, mul_smul, hc, show 3 = 2 + 1 by decide,
      add_smul, two_nsmul, hd, one_smul, zero_add]
  have hs : 15 • (a+c) = 0 := by rw [nsmul_add, a15, c15, hd]
  have he : 15 • (c-a) = 0 := by rw [nsmul_sub, c15, a15, sub_self]
  exact nb (field_period u a b c b h
    (fun f hf => odd_difference_constant f a b c hf 8 15 (by decide) rb hs he (by decide)))

/-- R77. Dla trzech arkuszy wystarczą okresy 9 i 15.
Trzecie przesunięcie b nie wymaga dodatkowego założenia. -/
theorem three_sheet_obstruction [Fintype G] (a b c : G)
    (ha : 9 • a = 0) (hc : 15 • c = 0) (u : G → Point) : ¬ separatedStar u a b c := by
  rintro ⟨h, na, _⟩
  have z := odd_axes_field_zero a b c 9 15 (by decide) (by decide) ha hc u h
  exact na (fun i => (z (i+a)).trans (z i).symm)

/-! ### Jądro powrotów projekcji -/

/-- Podgrupa przesunięć zachowujących każdy odczyt projekcji. -/
def returnGroup {D : Type} (q : G → D) : AddSubgroup G where
  carrier := {t | Periodic q t}
  zero_mem' := fun i => by rw [add_zero]
  add_mem' := fun {_ _} hp hq => Periodic.add_period hp hq
  neg_mem' := fun {_} hp => Periodic.neg hp

/-- Dwa elementy podgrupy to zero i jeden wspólny powrót d. -/
theorem two_returns (K : AddSubgroup G) [Fintype K] (hk : Fintype.card K = 2) :
    ∃ d : G, d+d = 0 ∧ ∀ x ∈ K, x = 0 ∨ x = d := by
  classical
  obtain ⟨v, w, _, h⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset K).card = 2 from hk)
  have e (x : K) : x = v ∨ x = w := by
    have hx := Finset.mem_univ x
    rw [h] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have pair : ∃ d : K, ∀ x : K, x = 0 ∨ x = d := by
    rcases e 0 with h₀ | h₀
    · exact ⟨w, fun x => (e x).imp_left (fun hx => hx.trans h₀.symm)⟩
    · exact ⟨v, fun x => (e x).symm.imp_left (fun hx => hx.trans h₀.symm)⟩
  obtain ⟨d, hd⟩ := pair
  have h₂ : d+d = 0 := by
    rw [← two_nsmul, ← hk]
    exact card_nsmul_eq_zero
  exact ⟨d, congrArg Subtype.val h₂, fun x hx =>
    (hd ⟨x, hx⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

/-- R77. Każda podgrupa zawierająca powroty po 3, 4 i 5 krokach ma
co najmniej cztery elementy, gdy pole rozdziela osie. -/
theorem return_group_minimum [Fintype G] (K : AddSubgroup G) (a b c : G)
    (ha : 3 • a ∈ K) (hb : 4 • b ∈ K) (hc : 5 • c ∈ K)
    (u : G → Point) (hu : separatedStar u a b c) : 4 ≤ Nat.card K := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  by_contra! hsmall
  by_cases hk : Fintype.card K = 2
  · obtain ⟨d, hd, he⟩ := two_returns K hk
    exact two_sheet_obstruction a b c d hd (he _ ha) (he _ hb) (he _ hc) u hu
  have hp : 0 < Fintype.card K := Fintype.card_pos
  have h₃ : Fintype.card K ∣ 3 := by
    rcases (show Fintype.card K = 1 ∨ Fintype.card K = 3 by omega) with h | h <;> simp [h]
  have zero (x : G) (hx : x ∈ K) : 3 • x = 0 := by
    obtain ⟨k, hk'⟩ := h₃
    have h₀ : Fintype.card K • x = 0 :=
      congrArg Subtype.val (card_nsmul_eq_zero (x := (⟨x, hx⟩ : K)))
    rw [hk', Nat.mul_comm, mul_smul, h₀, smul_zero]
  have ha' := zero _ ha
  have hc' := zero _ hc
  rw [← mul_smul] at ha' hc'
  exact three_sheet_obstruction a b c ha' hc' u hu

/-- Projekcja kroku o okresie n w bazie daje element jądra powrotów. -/
theorem projected_return {D : Type} [AddCommGroup D] (q : G → D) (t : G) (v : D)
    (h : ∀ i, q (i+t) = q i + v) {n : ℕ} (hn : n • v = 0) : n • t ∈ returnGroup q := by
  have step (k : ℕ) (i : G) : q (i+k • t) = q i + k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ← add_assoc, h, ih, succ_nsmul, add_assoc]
  change Periodic q (n • t)
  intro i
  rw [step, hn, add_zero]

end Translations

/-! ### Redukcja dowolnych komutujących permutacji do jednej orbity -/

section Orbits

variable {Ω : Type}

/-- R77. Grupa abelowa na orbicie powstaje jako iloraz przez stabilizator x.
Odwzorowanie e jest włożeniem całego ilorazu, a jego obraz to dokładnie orbita.
Działanie każdego g przechodzi w dodawanie jego klasy τ g. -/
theorem abelian_orbit [Finite Ω] (H : Type) [CommGroup H] [MulAction H Ω] (x : Ω) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (e : G ↪ Ω) (τ : H → G),
      e 0 = x ∧ Set.range e = MulAction.orbit H x ∧ ∀ g i, e (i + τ g) = g • e i := by
  let K := MulAction.stabilizer H x
  let E := MulAction.orbitEquivQuotientStabilizer H x
  let e : Additive (H ⧸ K) ↪ Ω :=
    ⟨fun i => (E.symm (Additive.toMul i)).val,
      Subtype.val_injective.comp (E.symm.injective.comp Additive.toMul.injective)⟩
  let τ : H → Additive (H ⧸ K) := fun g => Additive.ofMul (QuotientGroup.mk g)
  have he (g : H) : e (τ g) = g • x :=
    MulAction.orbitEquivQuotientStabilizer_symm_apply H x g
  have heq : Function.Surjective τ :=
    Additive.ofMul.surjective.comp QuotientGroup.mk_surjective
  have : Finite (Additive (H ⧸ K)) := Finite.of_injective _ e.injective
  refine ⟨Additive (H ⧸ K), inferInstance, Fintype.ofFinite _, e, τ, ?_, ?_, ?_⟩
  · have h₀ : τ 1 = 0 := by
      unfold τ
      rw [QuotientGroup.mk_one]
      rfl
    rw [← h₀, he, one_smul]
  · ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact (E.symm (Additive.toMul i)).property
    · intro hv
      refine ⟨Additive.ofMul (E ⟨v, hv⟩), ?_⟩
      exact congrArg Subtype.val (E.symm_apply_apply ⟨v, hv⟩)
  · intro g i
    obtain ⟨t, rfl⟩ := heq i
    have hm : τ (g*t) = τ g + τ t := by
      unfold τ
      rw [QuotientGroup.mk_mul, ofMul_mul]
    rw [add_comm, ← hm, he, he, mul_smul]

/-- R77. Trzy permutacje komutujące parami dają trzy stałe przesunięcia
na grupie jednej orbity. Nie zakładamy swobodnego ani przechodniego działania. -/
theorem commuting_orbit [Finite Ω] (A B C : Equiv.Perm Ω)
    (hAB : Commute A B) (hAC : Commute A C) (hBC : Commute B C) (x : Ω) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (e : G ↪ Ω) (a b c : G),
      e 0 = x ∧ Set.range e = MulAction.orbit (Subgroup.closure ({A, B, C} : Set (Equiv.Perm Ω))) x ∧
      (∀ i, e (i+a) = A (e i)) ∧ (∀ i, e (i+b) = B (e i)) ∧ (∀ i, e (i+c) = C (e i)) := by
  let H := Subgroup.closure ({A, B, C} : Set (Equiv.Perm Ω))
  have commuting : IsMulCommutative H := by
    apply Subgroup.isMulCommutative_closure
    rw [Set.pairwise_insert, Set.pairwise_pair]
    refine ⟨fun _ => ⟨hBC, hBC.symm⟩, ?_⟩
    intro g hg _
    rcases (Set.mem_insert_iff.mp hg) with rfl | hg
    · exact ⟨hAB, hAB.symm⟩
    · obtain rfl := Set.mem_singleton_iff.mp hg
      exact ⟨hAC, hAC.symm⟩
  let : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := isMulCommutative_iff.mp commuting }
  let gA : H := ⟨A, Subgroup.subset_closure (by simp)⟩
  let gB : H := ⟨B, Subgroup.subset_closure (by simp)⟩
  let gC : H := ⟨C, Subgroup.subset_closure (by simp)⟩
  obtain ⟨G, _, _, e, τ, h₀, hr, h⟩ := abelian_orbit H x
  exact ⟨G, inferInstance, inferInstance, e, τ gA, τ gB, τ gC, h₀, hr, h gA, h gB, h gC⟩

/-- Foremne gwiazdy dla ustalonej trójki dodatnich kroków w każdym punkcie. -/
def RegularStars (u : Ω → Point) (A B C : Ω → Ω) : Prop :=
  (∀ i, norm3 (u i) = 1) ∧ ∀ i, sixEdges (u i) (u (A i)) (u (B i)) (u (C i))

/-- R77. W każdym niepustym włóknie komutujących podniesień są co najmniej
cztery punkty. Podgrupa powrotów na orbicie x wstrzykuje się we włókno
nad p x. Wystarczają okresy 3, 4, 5 w bazie, bez osobnej struktury na włóknie. -/
theorem commuting_fiber_minimum [Finite Ω] {D : Type} [AddCommGroup D] (p : Ω → D)
    (A B C : Equiv.Perm Ω) (hAB : Commute A B) (hAC : Commute A C) (hBC : Commute B C)
    (v w z : D) (hv : 3 • v = 0) (hw : 4 • w = 0) (hz : 5 • z = 0)
    (pA : ∀ i, p (A i) = p i + v) (pB : ∀ i, p (B i) = p i + w)
    (pC : ∀ i, p (C i) = p i + z)
    (u : Ω → Point) (hu : RegularStars u A B C) (x : Ω) :
    4 ≤ Nat.card {y // p y = p x} := by
  obtain ⟨G, _, _, e, a, b, c, h₀, _, ea, eb, ec⟩ := commuting_orbit A B C hAB hAC hBC x
  let q := p ∘ e
  have ha := projected_return q a v (fun i => by simp only [q, Function.comp_apply, ea, pA]) hv
  have hb := projected_return q b w (fun i => by simp only [q, Function.comp_apply, eb, pB]) hw
  have hc := projected_return q c z (fun i => by simp only [q, Function.comp_apply, ec, pC]) hz
  have hs : separatedStar (u ∘ e) a b c := by
    apply separated_of_sixEdges _ _ _ _ (fun i => hu.1 (e i))
    intro i
    simp only [ea, eb, ec]
    exact hu.2 (e i)
  have he (t : returnGroup q) : p (e t) = p x := by
    have h : Periodic q (t : G) := t.property
    simpa only [q, Function.comp_apply, h₀] using h.eq
  let j : returnGroup q → {y // p y = p x} := fun t => ⟨e t, he t⟩
  have hj : Function.Injective j := by
    intro v₁ v₂ h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  exact (return_group_minimum _ a b c ha hb hc _ hs).trans
    (Nat.card_le_card_of_injective j hj)

/-- Komutujące podniesienia trzech kroków geometrycznych zegara 60.
Projekcja p nie musi mieć z góry ustalonego modelu arkuszy. -/
def Lifts60 (p : Ω → ZMod 60) (A B C : Equiv.Perm Ω) : Prop :=
  Commute A B ∧ Commute A C ∧ Commute B C ∧
  (∀ i, p (A i) = p i + 20) ∧ (∀ i, p (B i) = p i + 15) ∧ (∀ i, p (C i) = p i + 12)

/-- R77. Nad zegarem 60 rozmiar każdego napotkanego włókna jest co najmniej 4. -/
theorem lifts60_fiber_minimum [Finite Ω] (p : Ω → ZMod 60)
    (A B C : Equiv.Perm Ω) (h : Lifts60 p A B C) (u : Ω → Point)
    (hu : RegularStars u A B C) (x : Ω) : 4 ≤ Nat.card {y // p y = p x} := by
  obtain ⟨hAB, hAC, hBC, pA, pB, pC⟩ := h
  exact commuting_fiber_minimum p A B C hAB hAC hBC 20 15 12
    (by decide) (by decide) (by decide) pA pB pC u hu x

/-- R77. Ogólne komutujące permutacje nad 3 × 4 × 5 również podlegają
przeszkodzie. Dopuszczamy różne liczby punktów w poszczególnych włóknach. -/
theorem commuting_sheet_obstruction [Finite Ω] [Nonempty Ω]
    (p : Ω → ZMod 3 × ZMod 4 × ZMod 5) (A B C : Equiv.Perm Ω)
    (hAB : Commute A B) (hAC : Commute A C) (hBC : Commute B C)
    (pA : ∀ i, p (A i) = p i + (1,0,0)) (pB : ∀ i, p (B i) = p i + (0,1,0))
    (pC : ∀ i, p (C i) = p i + (0,0,1)) (small : ∀ t, Nat.card {y // p y = t} ≤ 3)
    (u : Ω → Point) : ¬ RegularStars u A B C := by
  intro hu
  obtain ⟨x⟩ := ‹Nonempty Ω›
  have bound := commuting_fiber_minimum p A B C hAB hAC hBC (1,0,0) (0,1,0) (0,0,1)
    (by decide) (by decide) (by decide) pA pB pC u hu x
  exact (by decide : ¬ 4 ≤ 3) (bound.trans (small (p x)))

end Orbits

/-! ## R77. Cykliczna konstrukcja na czterech arkuszach -/

/-- Zmiana kolejności końców cięciwy nie zmienia jej kwadratu. -/
theorem d2_symm (x y : Point) : d2 x y = d2 y x := by
  unfold d2
  ring

theorem sixEdges.rotate {x y z w : Point} (h : sixEdges x y z w) : sixEdges y z w x := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨d, e, (d2_symm _ _).trans a, f, (d2_symm _ _).trans b, (d2_symm _ _).trans c⟩

theorem sixEdges.reverse {x y z w : Point} (h : sixEdges x y z w) : sixEdges w z y x := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨(d2_symm _ _).trans f, (d2_symm _ _).trans e, (d2_symm _ _).trans c,
    (d2_symm _ _).trans d, (d2_symm _ _).trans b, (d2_symm _ _).trans a⟩

/-- Cztery kierunki z tego samego jednostkowego Ziarna i trzech kolejnych
kroków F(π/4). Arkusz wybiera kierunek, nie nakładamy dynamiki na pole. -/
def layerDirection (u : SeedPair) (j : ZMod 4) : Point :=
  let f := F (Real.pi/4)
  ![direction u, direction (f u), direction (f (f u)), direction (f (f (f u)))] j

theorem four_cases : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide

theorem layer_unit (u : SeedPair) (hu : normSq u = 1) (j : ZMod 4) :
    norm3 (layerDirection u j) = 1 := by
  rcases four_cases j with rfl | rfl | rfl | rfl
  · exact (norm3_direction u).trans (by rw [hu, one_pow])
  · change norm3 (direction (F _ u)) = 1
    rw [norm3_direction, F_preserves_normSq, hu, one_pow]
  · change norm3 (direction (F _ (F _ u))) = 1
    rw [norm3_direction, F_preserves_normSq, F_preserves_normSq, hu, one_pow]
  · change norm3 (direction (F _ (F _ (F _ u)))) = 1
    rw [norm3_direction, F_preserves_normSq, F_preserves_normSq, F_preserves_normSq, hu, one_pow]

/-- R77. Dodawanie 1, 2 i 3 w ℤ₄ odwiedza trzy pozostałe wierzchołki.
Równości sześciu cięciw pochodzą z twierdzenia R26 w L1. -/
theorem layer_edges (u : SeedPair) (hu : normSq u = 1) (hx : 3 * blochX u ^ 2 = 1)
    (j : ZMod 4) : sixEdges (layerDirection u j) (layerDirection u (j+1))
      (layerDirection u (j+2)) (layerDirection u (j+3)) := by
  have h : sixEdges (layerDirection u 0) (layerDirection u 1) (layerDirection u 2)
      (layerDirection u 3) := tetrahedron u hu hx
  rcases four_cases j with rfl | rfl | rfl | rfl
  · exact h
  · exact h.rotate
  · exact h.rotate.rotate
  · exact h.rotate.rotate.rotate

/-- Wartość kierunku w punkcie pokrycia zależy wyłącznie od cyklicznej warstwy. -/
def cyclicField {D : Type} (u : SeedPair) (i : D × ZMod 4) : Point := layerDirection u i.2

theorem cyclic_regular {D : Type} [AddCommGroup D] (v w z : D)
    (u : SeedPair) (hu : normSq u = 1) (hx : 3 * blochX u ^ 2 = 1) :
    RegularStars (cyclicField u) (fun i => i + (v,1)) (fun i => i + (w,2)) (fun i => i + (z,3)) :=
  ⟨fun i => layer_unit u hu i.2, fun i => layer_edges u hu hx i.2⟩

/-- R77. Na ℤ₆₀ × ℤ₄ kroki (20,1), (15,2), (12,3) realizują równocześnie
sześć kwadratów cięciw równych 8/3 w każdym z 240 węzłów. -/
theorem four_sheet_construction (u : SeedPair) (hu : normSq u = 1)
    (hx : 3 * blochX u ^ 2 = 1) :
    ∃ B : ZMod 60 × ZMod 4 → Point, (∀ i, norm3 (B i) = 1) ∧
      ∀ i, sixEdges (B i) (B (i + (20,1))) (B (i + (15,2))) (B (i + (12,3))) :=
  ⟨cyclicField u, cyclic_regular (20 : ZMod 60) 15 12 u hu hx⟩

/-- R77. Trzy dodatnie przesunięcia konstrukcji osiągają z każdego punktu
każdy inny punkt pokrycia. Kombinacje 5a + 3b + 3c oraz 9a dają odpowiednio
kroki (1,0) i (0,1), więc nie potrzeba oddzielnych orbit. -/
theorem cyclic_reachable (i j : ZMod 60 × ZMod 4) :
    ∃ r s t : ℕ, i + r • (20,1) + s • (15,2) + t • (12,3) = j := by
  let a : ZMod 60 × ZMod 4 := (20,1)
  let b : ZMod 60 × ZMod 4 := (15,2)
  let c : ZMod 60 × ZMod 4 := (12,3)
  have ex : 5 • a + 3 • b + 3 • c = (1,0) := by decide
  have ey : 9 • a = (0,1) := by decide
  let x := (j-i).1
  let y := (j-i).2
  refine ⟨x.val * 5 + y.val * 9, x.val * 3, x.val * 3, ?_⟩
  change i + (x.val * 5 + y.val * 9) • a + (x.val * 3) • b + (x.val * 3) • c = j
  calc
    _ = i + (x.val • (5 • a + 3 • b + 3 • c) + y.val • (9 • a)) := by
      simp only [add_smul, mul_smul, smul_add]
      abel
    _ = i + (x,y) := by
      rw [ex, ey]
      simp [Prod.smul_mk, nsmul_eq_mul]
    _ = j := add_sub_cancel i j

/-- R77. Minimalne okresy samych kroków pokrycia cyklicznego to 12, 4, 20.
W szczególności cztery arkusze nie narzucają okresów 6, 4, 10 z Box240. -/
theorem cyclic_periods :
    addOrderOf ((20,1) : ZMod 60 × ZMod 4) = 12 ∧
    addOrderOf ((15,2) : ZMod 60 × ZMod 4) = 4 ∧
    addOrderOf ((12,3) : ZMod 60 × ZMod 4) = 20 := by
  refine ⟨(addOrderOf_eq_iff (by decide : 0 < 12)).mpr ⟨by decide, ?_⟩,
    (addOrderOf_eq_iff (by decide : 0 < 4)).mpr ⟨by decide, ?_⟩,
    (addOrderOf_eq_iff (by decide : 0 < 20)).mpr ⟨by decide, ?_⟩⟩
  all_goals
    intro k hk hk'
    interval_cases k <;> decide

/-- R77. Świadek z L1 osiągający oba ekstrema na zegarze 60 spełnia również
warunek 3X² = 1 użyty w konstrukcji. Nie postulujemy istnienia takiego stanu. -/
theorem four_sheet_witness :
    ∃ u : SeedPair, normSq u = 1 ∧ 3 * blochX u ^ 2 = 1 ∧
      bestReadings (F (Real.pi/60)) u 20 15 ∧
      RegularStars (cyclicField u : ZMod 60 × ZMod 4 → Point)
        (fun i => i + (20,1)) (fun i => i + (15,2)) (fun i => i + (12,3)) := by
  obtain ⟨u, hu, _, h, _⟩ := precise_witness
  have hx : 3 * blochX u ^ 2 = 1 := by
    have e := best_iff 60 20 15 (by decide) (by decide) (by decide) _
      (SeedCore.L0_RayActionAndPhaseSymmetry.admissible_F _) u hu
    norm_num at e
    exact (e.mp h).2.1
  exact ⟨u, hu, hx, h, cyclic_regular _ _ _ u hu hx⟩

/-! ### Minimalność w tej samej klasie pokryć co konstrukcja -/

/-- Dopuszczalna liczba arkuszy oznacza surjektywną projekcję z jednakowo
licznymi włóknami, trzy komutujące permutacje nad ustalonymi krokami bazy
i pole foremnych gwiazd. Nie zadano grupy ani numeracji na włóknie. -/
def HasSheets {D : Type} [AddCommGroup D] (v w z : D) (n : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (p : Ω → D) (A B C : Equiv.Perm Ω) (u : Ω → Point),
    Function.Surjective p ∧ (∀ t, Nat.card {i // p i = t} = n) ∧
    Commute A B ∧ Commute A C ∧ Commute B C ∧
    (∀ i, p (A i) = p i + v) ∧ (∀ i, p (B i) = p i + w) ∧ (∀ i, p (C i) = p i + z) ∧
    RegularStars u A B C

theorem commute_translations {G : Type} [AddCommGroup G] (a b : G) :
    Commute (Equiv.addRight a) (Equiv.addRight b) := by
  apply Equiv.Perm.ext
  intro i
  exact add_right_comm i b a

theorem cyclic_fiber_card {D : Type} (t : D) : Nat.card {i : D × ZMod 4 // i.1 = t} = 4 := by
  let e : {i : D × ZMod 4 // i.1 = t} ≃ ZMod 4 :=
    { toFun := fun i => i.val.2
      invFun := fun j => ⟨(t,j), rfl⟩
      left_inv := fun i => Subtype.ext (Prod.ext i.property.symm rfl)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_zmod 4)

/-- R77. Cykliczny świadek spełnia wszystkie założenia o permutacjach,
a włókno nad każdym punktem ma dokładnie cztery elementy. -/
theorem four_sheets_suffice {D : Type} [AddCommGroup D] [Finite D] (v w z : D) :
    HasSheets v w z 4 := by
  obtain ⟨u, hu, hx, _⟩ := four_sheet_witness
  exact ⟨D × ZMod 4, inferInstance, Prod.fst, Equiv.addRight (v,1), Equiv.addRight (w,2),
    Equiv.addRight (z,3), cyclicField u, fun t => ⟨(t,0), rfl⟩, cyclic_fiber_card,
    commute_translations _ _, commute_translations _ _, commute_translations _ _,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, cyclic_regular v w z u hu hx⟩

/-- R77. W klasie komutujących podniesień kroków z okresami 3, 4, 5 na
skończonej bazie abelowej minimum liczby arkuszy wynosi dokładnie cztery. -/
theorem minimum_sheets_of_periods {D : Type} [AddCommGroup D] [Finite D] (v w z : D)
    (hv : 3 • v = 0) (hw : 4 • w = 0) (hz : 5 • z = 0) :
    IsLeast {n | HasSheets v w z n} 4 := by
  refine ⟨four_sheets_suffice v w z, ?_⟩
  rintro n ⟨Ω, _, p, A, B, C, u, surj, card, hAB, hAC, hBC, pA, pB, pC, hu⟩
  obtain ⟨x, _⟩ := surj 0
  have bound := commuting_fiber_minimum p A B C hAB hAC hBC v w z hv hw hz pA pB pC u hu x
  rwa [card] at bound

/-- R77. Minimum na bazie 3 × 4 × 5 dla dodatnich przesunięć współrzędnych. -/
theorem minimum_sheets :
    IsLeast {n | HasSheets ((1,0,0) : ZMod 3 × ZMod 4 × ZMod 5) (0,1,0) (0,0,1) n} 4 :=
  minimum_sheets_of_periods _ _ _ (by decide) (by decide) (by decide)

/-- R77. To samo minimum dla kroków geometrycznych 20, 15, 12 na zegarze 60. -/
theorem minimum_sheets_60 : IsLeast {n | HasSheets (20 : ZMod 60) 15 12 n} 4 :=
  minimum_sheets_of_periods _ _ _ (by decide) (by decide) (by decide)

/-! ## R52, R76, R77. Rozdzielenie bazy i skrzynki 6 × 4 × 10 z L2

Adresy bitowe i cykliczne dają różne reguły ruchu na czterech stanach.
Poniższe wyniki dotyczą wyłącznie statycznego przypisania kierunków.
-/

open SeedCore.L2_Memory240

theorem step_mod {n m : ℕ} (h : n ∣ m) (k : ℕ) :
    (((k + 1) % m : ℕ) : ZMod n) = (k : ZMod n) + 1 := by
  have e := (ZMod.natCast_eq_natCast_iff ((k+1) % m) (k+1) n).mpr
    (Nat.mod_mod_of_dvd (k+1) h)
  simpa only [Nat.cast_add, Nat.cast_one] using e

/-- Kolor na 6 × 4 × 10 określa parzystość sumy trzech współrzędnych. -/
def boxColor (i : Box240) : ZMod 2 := (i.1.val : ZMod 2) + i.2.1.val + i.2.2.val

/-- R52. Po zmianie okresów na 6, 4 i 10 szachownica istnieje
i każdy z trzech kroków zmienia jej kolor. -/
theorem box240_checker (i : Box240) :
    boxColor (stepX i) = boxColor i + 1 ∧ boxColor (stepY i) = boxColor i + 1 ∧
    boxColor (stepZ i) = boxColor i + 1 := by
  simp only [boxColor, stepX, stepY, stepZ, step_mod (by decide : 2 ∣ 6),
    step_mod (by decide : 2 ∣ 4), step_mod (by decide : 2 ∣ 10)]
  exact ⟨by abel, by abel, by abel⟩

/-- Projekcja o kroku 1 modulo n wyklucza powrót w czasie ściśle między 0 i n. -/
theorem period_from_projection {Ω : Type} (f : Ω → Ω) (n : ℕ) (p : Ω → ZMod n)
    (step : ∀ i, p (f i) = p i + 1) (x : Ω) (ret : Function.IsPeriodicPt f n x) :
    Function.minimalPeriod f x = n := by
  have h (k : ℕ) : p (f^[k] x) = p x + k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', step, ih, Nat.cast_succ, add_assoc]
  have hmin : f^[Function.minimalPeriod f x] x = x := Function.isPeriodicPt_minimalPeriod f x
  have e := h (Function.minimalPeriod f x)
  rw [hmin] at e
  exact Nat.dvd_antisymm ret.minimalPeriod_dvd ((ZMod.natCast_eq_zero_iff _ _).mp
    (add_left_cancel (e.symm.trans (add_zero _).symm)))

/-- Jednostkowy krok na pojedynczej współrzędnej skrzynki. -/
def nextFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem box240_iterates (i : Box240) (k : ℕ) :
    stepX^[k] i = (nextFin^[k] i.1, i.2) ∧
    stepY^[k] i = (i.1, nextFin^[k] i.2.1, i.2.2) ∧
    stepZ^[k] i = (i.1, i.2.1, nextFin^[k] i.2.2) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply' stepX, Function.iterate_succ_apply' stepY,
      Function.iterate_succ_apply' stepZ, ih.1, ih.2.1, ih.2.2,
      Function.iterate_succ_apply' nextFin, Function.iterate_succ_apply' nextFin,
      Function.iterate_succ_apply' nextFin]
    exact ⟨rfl, rfl, rfl⟩

/-- R76. Na Box240 minimalne okresy kolejnych współrzędnych to 6, 4 i 10,
więc przesłanka dwóch nieparzystych okresów już nie zachodzi. -/
theorem box240_periods (i : Box240) :
    Function.minimalPeriod stepX i = 6 ∧ Function.minimalPeriod stepY i = 4 ∧
    Function.minimalPeriod stepZ i = 10 := by
  have h₆ : ∀ j : Fin 6, nextFin^[6] j = j := by decide
  have h₄ : ∀ j : Fin 4, nextFin^[4] j = j := by decide
  have h₁₀ : ∀ j : Fin 10, nextFin^[10] j = j := by decide
  refine ⟨period_from_projection stepX 6 (fun x => x.1.val) (fun x => step_mod (dvd_refl 6) _) i ?_,
    period_from_projection stepY 4 (fun x => x.2.1.val) (fun x => step_mod (dvd_refl 4) _) i ?_,
    period_from_projection stepZ 10 (fun x => x.2.2.val) (fun x => step_mod (dvd_refl 10) _) i ?_⟩
  · change stepX^[6] i = i
    rw [(box240_iterates i 6).1, h₆]
  · change stepY^[4] i = i
    rw [(box240_iterates i 4).2.1, h₄]
  · change stepZ^[10] i = i
    rw [(box240_iterates i 10).2.2, h₁₀]

/-- Indeks służy wyłącznie do wyboru jednego z czterech kierunków.
Nie zachowuje dodawania między grupą bitów a ℤ₄. -/
def bitIndex (b : HistoryBits) : ZMod 4 := (if b.1 then 1 else 0) + (if b.2 then 2 else 0)

/-- R77. Żadne etykietowanie nie zamienia inwolucji flipA w cykliczny krok +1. -/
theorem no_bit_shift_conjugacy :
    ¬ ∃ g : HistoryBits → ZMod 4, ∀ b, g (flipA b) = g b + 1 := by
  rintro ⟨g, h⟩
  have e := h (flipA (false,false))
  rw [h (false,false)] at e
  change g (false,false) = g (false,false) + 1 + 1 at e
  rw [add_assoc] at e
  exact (by decide : (1 : ZMod 4) + 1 ≠ 0) (add_left_cancel (e.symm.trans (add_zero _).symm))

def bitField (u : SeedPair) (i : Place240) : Point := layerDirection u (bitIndex i.1)

/-- R77. Dwa bity historii dają osobną konstrukcję przez cztery etykiety.
Trzy odwrócenia bitów odwiedzają trzy pozostałe wierzchołki. -/
theorem place240_regular (u : SeedPair) (hu : normSq u = 1) (hx : 3 * blochX u ^ 2 = 1) :
    RegularStars (bitField u) eastPlace northPlace upPlace := by
  refine ⟨fun i => layer_unit _ hu _, ?_⟩
  rintro ⟨⟨a, b⟩, t⟩
  have h := layer_edges u hu hx 0
  cases a <;> cases b
  · exact h
  · exact h.rotate.rotate
  · exact h.reverse.rotate.rotate
  · exact h.reverse

/-- R76, R77. Po przeniesieniu przez kanoniczną kartę z L2 układ gwiazd
foremnych istnieje w każdym węźle 6 × 4 × 10. Używamy zgodności kroków
z kartą, samo porównanie liczności nie wystarcza. -/
theorem box240_regular (u : SeedPair) (hu : normSq u = 1) (hx : 3 * blochX u ^ 2 = 1) :
    RegularStars (bitField u ∘ locate240) stepX stepY stepZ := by
  have h := place240_regular u hu hx
  refine ⟨fun i => h.1 (locate240 i), ?_⟩
  intro i
  obtain ⟨e, n, z⟩ := locate240_equivariant i
  simp only [Function.comp_apply, e, n, z]
  exact h.2 (locate240 i)

/-! ## Zależności aksjomatyczne wszystkich jawnych deklaracji -/

#print axioms even_side_prime
#print axioms one_even
#print axioms checker_steps
#print axioms checker_even
#print axioms no_checker
#print axioms mixed_steps
#print axioms stride
#print axioms sample
#print axioms stride_mul_side
#print axioms stride_return
#print axioms sample_C
#print axioms swapped_C
#print axioms no_local_board
#print axioms Point
#print axioms norm3
#print axioms edgeSum
#print axioms sixEdges
#print axioms norm3_direction
#print axioms norm3_eq_zero
#print axioms edgeSum_identity
#print axioms edgeSum_le
#print axioms sixEdges.edgeSum_eq
#print axioms d2_ne
#print axioms edgeSum_eq_iff
#print axioms starSum
#print axioms symShift
#print axioms separatedStar
#print axioms separated_of_sixEdges
#print axioms shift_adjoint
#print axioms star_adjoint
#print axioms reverse_star
#print axioms cube_zero
#print axioms odd_cancel
#print axioms odd_axes_zero
#print axioms star_components
#print axioms odd_axes_field_zero
#print axioms impossible_tetra_field
#print axioms no_60_star
#print axioms no_channel_star
#print axioms coprime_period
#print axioms pair_period
#print axioms twice_constant
#print axioms odd_difference_constant
#print axioms field_period
#print axioms double_return
#print axioms sum_return
#print axioms odd_step_constant
#print axioms two_sheet_obstruction
#print axioms three_sheet_obstruction
#print axioms returnGroup
#print axioms two_returns
#print axioms return_group_minimum
#print axioms projected_return
#print axioms abelian_orbit
#print axioms commuting_orbit
#print axioms RegularStars
#print axioms commuting_fiber_minimum
#print axioms Lifts60
#print axioms lifts60_fiber_minimum
#print axioms commuting_sheet_obstruction
#print axioms d2_symm
#print axioms sixEdges.rotate
#print axioms sixEdges.reverse
#print axioms layerDirection
#print axioms four_cases
#print axioms layer_unit
#print axioms layer_edges
#print axioms cyclicField
#print axioms cyclic_regular
#print axioms four_sheet_construction
#print axioms cyclic_reachable
#print axioms cyclic_periods
#print axioms four_sheet_witness
#print axioms HasSheets
#print axioms commute_translations
#print axioms cyclic_fiber_card
#print axioms four_sheets_suffice
#print axioms minimum_sheets_of_periods
#print axioms minimum_sheets
#print axioms minimum_sheets_60
#print axioms step_mod
#print axioms boxColor
#print axioms box240_checker
#print axioms period_from_projection
#print axioms nextFin
#print axioms box240_iterates
#print axioms box240_periods
#print axioms bitIndex
#print axioms no_bit_shift_conjugacy
#print axioms bitField
#print axioms place240_regular
#print axioms box240_regular

end SeedCore.L2_OddAxisObstructionAndSheets
