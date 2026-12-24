import SeedCore.L1_AxisSamplingAndDimension
import SeedCore.L1_GeometricExtremaToClock
import SeedCore.L2_Memory240
import SeedCore.L0_Seed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fala 31B · L2 · Pamięć, zapis i kalibracja kierunków

R35–36 oddzielają liczenie i przygotowanie słowa od zapisu. R86–87,
R90 i R96 ograniczają przełączniki. R91–92 i R95 konstruują kod
czterech słów przy sześćdziesięciu chwilach. R94 daje próbę naprzemienną.
Adres jest możliwością odczytu. Nie zakłada się niezależnych rejestrów na każdym adresie.
-/

set_option autoImplicit false

/-!
## R35 i R36. Koszt liczenia i pasmo odczytu

R35 liczy powroty od zera. Stan rejestru jest jawnym argumentem odczytu.
W R36 przygotowujemy współczynniki przed pierwszą próbką. Odczyt tego samego
sygnału w kolejnych chwilach nie jest operacją przełączenia wybranej litery.
-/

noncomputable section

namespace SeedCore.L2_HistoryCoding240

open Real SeedCore.L0_Seed SeedCore.L1_Clock12_60
open SeedCore.L0_RayActionAndPhaseSymmetry (F_twice iterate_Q)
open SeedCore.L1_GeometricExtremaToClock (sampled_order)
open SeedCore.L1_AxisSamplingAndDimension (equal_dials axis_Q_norm phaseStep_pow_rot axisRot_exp)

namespace Storage

/-! ### R35. Rzeczywista orbita par amplitud i dolne ograniczenie pamięci -/

/-- R35. Warunek na krok wyznacza dokładny rząd mnożnika wskazówki. -/
theorem cycle_order (w : ℝ) (q : ℕ) (hq : (q : ℝ) * w = π) :
    orderOf (phaseStep w) = q := by
  have hn : q ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at hq
    exact pi_ne_zero hq.symm
  have hw : w = π / q := (eq_div_iff (by exact_mod_cast hn : (q : ℝ) ≠ 0)).2
    ((mul_comm w _).trans hq)
  rw [hw, sampled_order hn]

/-- R35. Po dwóch obiegach wraca nawet sama para, bez ilorazu przez fazę. -/
theorem two_returns (w : ℝ) (q : ℕ) (hq : (q : ℝ) * w = π) (u : SeedPair) :
    (F w)^[q * 2] u = u := by
  have hs : (F w)^[2] = Q (2 * w) := funext (F_twice w)
  rw [Nat.mul_comm q, Function.iterate_mul, hs, iterate_Q,
    show (q : ℝ) * (2 * w) = 2 * π by rw [mul_left_comm, hq]]
  simp [Q, cos_two_pi, sin_two_pi]

/-- R35. Nawet przy dostępie do obu amplitud dekoder musi odróżniać
w samym rejestrze wszystkie parzyste indeksy spośród 0, …, K−1.
Nie trzeba tu ani nieparzystości q, ani założenia o znaku X. -/
theorem memory_bound {A : Type} [Fintype A] (w : ℝ) (q K : ℕ)
    (hq : (q : ℝ) * w = π) (u : SeedPair) (record : ℕ → A) (read : SeedPair → A → ℕ)
    (ok : ∀ k : ℕ, k < K → read ((F w)^[q * k] u) (record k) = k) :
    (K + 1) / 2 ≤ Fintype.card A := by
  let r : Fin ((K + 1) / 2) → A := fun i => record (2 * i.val)
  have dec (i : Fin ((K + 1) / 2)) : read u (r i) = 2 * i.val := by
    have h := ok (2 * i.val) (by omega)
    rw [← Nat.mul_assoc, Function.iterate_mul,
      Function.iterate_fixed (two_returns w q hq u)] at h
    exact h
  have inj : Function.Injective r := by
    intro i j e
    have h := (dec i).symm.trans ((congrArg (read u) e).trans (dec j))
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r inj

/-- R35. Składowa osiowa przy dowolnej liczbie kroków F. -/
theorem iterate_X (w : ℝ) (u : SeedPair) (j : ℕ) :
    blochX ((F w)^[j] u) = (-1 : ℝ) ^ j * blochX u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', F_negates_blochX, ih, pow_succ]
    ring

/-- R35. Przy nieparzystym okresie q każdy obieg zmienia znak X
i zwraca wskazówkę C. -/
theorem return_readings (w : ℝ) (q : ℕ) (hq : (q : ℝ) * w = π) (ho : Odd q)
    (u : SeedPair) (k : ℕ) :
    blochX ((F w)^[q * k] u) = (-1 : ℝ) ^ k * blochX u ∧
    blochC ((F w)^[q * k] u) = blochC u := by
  have he : phaseStep w ^ q = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, cycle_order w q hq]
  rw [iterate_X, pow_mul, ho.neg_one_pow, iterate_F_blochC, pow_mul, he, one_pow, one_mul]
  exact ⟨rfl, rfl⟩

/-- R35. Rejestr podaje liczbę zakończonych par obiegów. Znak X dostarcza reszty. -/
def readSlot (u : SeedPair) (slot : ℕ) : ℕ :=
  2 * slot + if 0 < blochX u then 0 else 1

/-- R35. Wzór odczytu dla każdego numeru powrotu. -/
theorem read_return (w : ℝ) (q : ℕ) (hq : (q : ℝ) * w = π) (ho : Odd q)
    (u : SeedPair) (hx : 0 < blochX u) (k : ℕ) :
    readSlot ((F w)^[q * k] u) (k / 2) = k := by
  rw [readSlot, (return_readings w q hq ho u k).1]
  rcases Nat.even_or_odd k with he | he
  · rw [he.neg_one_pow, one_mul, ite_eq_left hx]
    have := Nat.even_iff.mp he
    omega
  · rw [he.neg_one_pow, neg_one_mul, ite_eq_right (not_lt.mpr (neg_nonpos.mpr hx.le))]
    have := Nat.odd_iff.mp he
    omega

/-- R35. Dokładnie ⌈K/2⌉ stanów dodatkowych wystarcza. Dla K = 0 zbiór
indeksów i rejestr są puste, więc nie zakładamy istnienia stanu startowego. -/
theorem sharp_storage (w : ℝ) (q K : ℕ) (hq : (q : ℝ) * w = π) (ho : Odd q)
    (u : SeedPair) (hx : 0 < blochX u) :
    ∃ read : SeedPair → Fin ((K + 1) / 2) → ℕ, ∀ k : Fin K,
      ∃ slot : Fin ((K + 1) / 2), slot.val = k.val / 2 ∧
        read ((F w)^[q * k.val] u) slot = k.val := by
  refine ⟨fun p s => readSlot p s.val, fun k => ?_⟩
  exact ⟨⟨k.val / 2, by omega⟩, rfl, read_return w q hq ho u hx k.val⟩

/-- R35. Dla dowolnego skończonego alfabetu rejestru warunek liczności
jest konieczny i wystarczający. Zapis definiujemy tylko na Fin K, co obejmuje
również K = 0 i pusty alfabet. -/
theorem storage_iff {A : Type} [Fintype A] (w : ℝ) (q K : ℕ) (hq : (q : ℝ) * w = π)
    (ho : Odd q) (u : SeedPair) (hx : 0 < blochX u) :
    (∃ (record : Fin K → A) (read : SeedPair → A → ℕ),
      ∀ k : Fin K, read ((F w)^[q * k.val] u) (record k) = k.val) ↔
    (K + 1) / 2 ≤ Fintype.card A := by
  constructor
  · rintro ⟨record, read, ok⟩
    by_cases hK : 0 < K
    · let idx (i : ℕ) : Fin K := ⟨i % K, Nat.mod_lt _ hK⟩
      apply memory_bound w q K hq u (fun i => record (idx i)) read
      intro i hi
      have e : idx i = (⟨i, hi⟩ : Fin K) := Fin.ext (Nat.mod_eq_of_lt hi)
      rw [e]
      exact ok ⟨i, hi⟩
    · omega
  · intro h
    let e := Fintype.equivFin A
    refine ⟨fun i => e.symm ⟨i.val / 2, by omega⟩, fun p a => readSlot p (e a).val,
      fun i => ?_⟩
    dsimp only
    rw [e.apply_symm_apply]
    exact read_return w q hq ho u hx i.val

/-! ### R35. Autonomiczna aktualizacja rejestru, bez zewnętrznego numeru taktu -/

/-- R35. Detektor sprawdza aktualny znak X i położenie C na nieujemnej półosi.
W zastosowaniu wskazówka jest niezerowa przez cały ruch. -/
def pulse (u : SeedPair) : Prop :=
  0 < blochX u ∧ blochC u = (‖blochC u‖ : ℂ)

/-- R35. Dla podanej kalibracji impuls przypada dokładnie co dwa obiegi. -/
theorem pulse_iff (w : ℝ) (q : ℕ) (hq : (q : ℝ) * w = π) (ho : Odd q)
    (u : SeedPair) (hx : 0 < blochX u) (hy : (blochC u).im = 0)
    (hz : 0 < (blochC u).re) (j : ℕ) :
    pulse ((F w)^[j] u) ↔ q * 2 ∣ j := by
  have hc : blochC u ≠ 0 := fun h => hz.ne' (by rw [h, Complex.zero_re])
  have hv : blochC u = ((blochC u).re : ℂ) := Complex.ext rfl hy
  have hn : ‖blochC u‖ = (blochC u).re := by
    conv => lhs; rw [hv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  rw [pulse, equal_dials, axis_Q_norm, hn, ← hv]
  constructor
  · rintro ⟨hX, hC⟩
    have hd := (dial_return_iff w u hc j).mp ((equal_dials u w j).trans hC)
    rw [cycle_order w q hq] at hd
    obtain ⟨k, rfl⟩ := hd
    rcases Nat.even_or_odd k with he | he
    · exact mul_dvd_mul_left q (even_iff_two_dvd.mp he)
    · rw [(return_readings w q hq ho u k).1, he.neg_one_pow, neg_one_mul] at hX
      exact False.elim ((not_lt.mpr (neg_nonpos.mpr hx.le)) hX)
  · rintro ⟨k, rfl⟩
    rw [← equal_dials, Function.iterate_mul _ (q * 2) k,
      Function.iterate_fixed (two_returns w q hq u)]
    exact ⟨hx, rfl⟩

/-- R35. Jeden krok na parze i na dodatkowym rejestrze dowolnego typu.
Warunek impulsu sprawdzamy po wykonaniu F. -/
def advance {A : Type} (w : ℝ) (next : A → A) (p : SeedPair × A) : SeedPair × A := by
  classical
  exact (F w p.1, if pulse (F w p.1) then next p.2 else p.2)

/-- R35. Liczba wywołań aktualizacji po j taktach jest równa ⌊j/(2q)⌋. -/
theorem advance_iterate {A : Type} (w : ℝ) (q : ℕ) (hq : (q : ℝ) * w = π) (ho : Odd q)
    (u : SeedPair) (hx : 0 < blochX u) (hy : (blochC u).im = 0)
    (hz : 0 < (blochC u).re) (next : A → A) (a : A) (j : ℕ) :
    (advance w next)^[j] (u, a) = ((F w)^[j] u, next^[j / (q * 2)] a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, advance]
    simp only [← Function.iterate_succ_apply' (F w), pulse_iff w q hq ho u hx hy hz,
      Nat.succ_div]
    split
    · rw [Function.iterate_succ_apply' next]
    · rfl

/-- R35. Odczyt stanu całego urządzenia co q taktów. -/
theorem advance_returns {A : Type} (w : ℝ) (q : ℕ) (hq : (q : ℝ) * w = π) (ho : Odd q)
    (u : SeedPair) (hx : 0 < blochX u) (hy : (blochC u).im = 0)
    (hz : 0 < (blochC u).re) (next : A → A) (a : A) (k : ℕ) :
    (advance w next)^[q * k] (u, a) = ((F w)^[q * k] u, next^[k / 2] a) := by
  have hpos : 0 < q := by obtain ⟨m, hm⟩ := ho; omega
  rw [advance_iterate w q hq ho u hx hy hz, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left k hpos]

/-- R35. Szczególny licznik z krokiem π/3 i jednym jawnym rejestrem całkowitym. -/
def tick : SeedPair × ℤ → SeedPair × ℤ := advance (π / 3) (fun s : ℤ => s + 1)

/-- R35. Po 3k taktach rejestr zawiera ⌊k/2⌋, mimo że sama para co sześć
taktów wraca do początku. -/
theorem autonomous_counter (u : SeedPair) (hx : 0 < blochX u) (hy : (blochC u).im = 0)
    (hz : 0 < (blochC u).re) (k : ℕ) :
    tick^[3 * k] (u, 0) = ((F (π / 3))^[3 * k] u, ((k / 2 : ℕ) : ℤ)) := by
  have h (n : ℕ) : (fun s : ℤ => s + 1)^[n] 0 = (n : ℤ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
  rw [tick, advance_returns _ 3 (by push_cast; ring) (by decide) u hx hy hz, h]

open scoped Fin.CommRing in
/-- R35. Granicę osiąga także automat skończony. Dla dodatniego K cykliczny
rejestr ma dokładnie ⌈K/2⌉ stanów, bez przepełnienia w żądanym przedziale. -/
theorem autonomous_sharp (w : ℝ) (q K : ℕ) (hq : (q : ℝ) * w = π) (ho : Odd q)
    (hK : 0 < K) (u : SeedPair) (hx : 0 < blochX u) (hy : (blochC u).im = 0)
    (hz : 0 < (blochC u).re) :
    ∃ (next : Fin ((K + 1) / 2) → Fin ((K + 1) / 2)) (a : Fin ((K + 1) / 2)),
      ∀ k : Fin K,
        let p := (advance w next)^[q * k.val] (u, a)
        p.2.val = k.val / 2 ∧ readSlot p.1 p.2.val = k.val := by
  let m := (K + 1) / 2
  have : NeZero m := ⟨by dsimp only [m]; omega⟩
  let next : Fin m → Fin m := fun s => s + 1
  have it (n : ℕ) : next^[n] 0 = (n : Fin m) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
  refine ⟨next, 0, fun k => ?_⟩
  have hl : k.val / 2 < m := by dsimp only [m]; omega
  dsimp only
  rw [advance_returns w q hq ho u hx hy hz, it, Fin.val_natCast, Nat.mod_eq_of_lt hl]
  exact ⟨rfl, read_return w q hq ho u hx k.val⟩

end Storage

namespace Capacity

/-! ### R36. Odczyt drugiej harmonicznej i ograniczenie sześciu znaków -/

/-- R36. Rzeczywisty sygnał z wyrazem stałym, pierwszą i drugą harmoniczną.
Współczynniki b, u, v są ustalone dla całego przebiegu. -/
def trace2 (z : ℂ) (b : ℝ) (u v : ℂ) (k : ℕ) : ℝ :=
  b + (u * z ^ k).re + (v * (z ^ 2) ^ k).re

/-- R36. Sześć ściśle naprzemiennych znaków, z obiema polaryzacjami.
Zero nie jest ani dodatnim, ani ujemnym odczytem. -/
def alternating (f : ℕ → ℝ) : Prop :=
  (0 < f 0 ∧ f 1 < 0 ∧ 0 < f 2 ∧ f 3 < 0 ∧ 0 < f 4 ∧ f 5 < 0) ∨
  (f 0 < 0 ∧ 0 < f 1 ∧ f 2 < 0 ∧ 0 < f 3 ∧ f 4 < 0 ∧ 0 < f 5)

/-- R36. Waga różnicy f(4) − f(1) w rekurencji próbek numerowanych od zera. -/
def weight (c : ℝ) : ℝ := 4 * c ^ 2 + 2 * c - 1

/-- R36. Wielomian z czynnikiem 1 − x i dwoma czynnikami kwadratowymi
zeruje wkład każdej harmonicznej oddzielnie. -/
theorem mode_identity (c : ℝ) (x a : ℂ)
    (hx : 1 - 2 * (c : ℂ) * x + x ^ 2 = 0 ∨
          1 - 2 * (2 * (c : ℂ) ^ 2 - 1) * x + x ^ 2 = 0) :
    (a * x ^ 0).re - (a * x ^ 5).re +
      weight c * ((a * x ^ 4).re - (a * x ^ 1).re) +
      (2 * c * weight c) * ((a * x ^ 2).re - (a * x ^ 3).re) = 0 := by
  have h : a * x ^ 0 - a * x ^ 5 +
      (weight c : ℂ) * (a * x ^ 4 - a * x ^ 1) +
      ((2 * c * weight c : ℝ) : ℂ) * (a * x ^ 2 - a * x ^ 3) = 0 := by
    calc
      _ = a * (1 - x) * (1 - 2 * (c : ℂ) * x + x ^ 2) *
          (1 - 2 * (2 * (c : ℂ) ^ 2 - 1) * x + x ^ 2) := by
        unfold weight
        push_cast
        ring
      _ = 0 := by rcases hx with e | e <;> rw [e] <;> ring
  simpa only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.zero_re]
    using congrArg Complex.re h

/-- R36. Zależność sześciu kolejnych próbek wynika z równania kroku.
Nie zakładamy tu ograniczeń na amplitudy ani okres. -/
theorem recurrence (c : ℝ) (z : ℂ) (hz : 1 - 2 * (c : ℂ) * z + z ^ 2 = 0)
    (b : ℝ) (u v : ℂ) :
    let f := trace2 z b u v
    f 0 - f 5 + weight c * (f 4 - f 1) + (2 * c * weight c) * (f 2 - f 3) = 0 := by
  have h₂ : 1 - 2 * (2 * (c : ℂ) ^ 2 - 1) * z ^ 2 + (z ^ 2) ^ 2 = 0 := by
    linear_combination (1 + 2 * (c : ℂ) * z + z ^ 2) * hz
  dsimp only [trace2]
  linear_combination mode_identity c z u (.inl hz) + mode_identity c (z ^ 2) v (.inr h₂)

/-- R36. Dla c ≥ 1/2 obie wagi rekurencji są ściśle dodatnie. -/
theorem positive_weights (c : ℝ) (hc : 1 / 2 ≤ c) :
    0 < weight c ∧ 0 < 2 * c * weight c := by
  have hw : 0 < weight c := by unfold weight; nlinarith
  exact ⟨hw, mul_pos (by linarith) hw⟩

/-- R36. Przy c ≥ 1/2 sześć naprzemiennych znaków przeczyłoby
rekurencji z dodatnimi wagami. Teza obejmuje dowolne b, u, v. -/
theorem no_six (c : ℝ) (z : ℂ) (hz : 1 - 2 * (c : ℂ) * z + z ^ 2 = 0)
    (hc : 1 / 2 ≤ c) (b : ℝ) (u v : ℂ) : ¬ alternating (trace2 z b u v) := by
  obtain ⟨ha, hb⟩ := positive_weights c hc
  have h := recurrence c z hz b u v
  rintro (⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩)
  · exact (add_pos (add_pos (sub_pos.mpr (h5.trans h0))
      (mul_pos ha (sub_pos.mpr (h1.trans h4))))
      (mul_pos hb (sub_pos.mpr (h3.trans h2)))).ne' h
  · exact (add_neg (add_neg (sub_neg.mpr (h0.trans h5))
      (mul_neg_of_pos_of_neg ha (sub_neg.mpr (h4.trans h1))))
      (mul_neg_of_pos_of_neg hb (sub_neg.mpr (h2.trans h3)))).ne h

/-- R36. Mnożnik obrotu SEED spełnia równanie kwadratowe o współczynniku cos θ. -/
theorem rot_quadratic (θ : ℝ) :
    1 - 2 * (Real.cos θ : ℂ) * rot θ + rot θ ^ 2 = 0 := by
  have ht : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  unfold rot
  linear_combination (Real.sin θ : ℂ) ^ 2 * Complex.I_sq - ht

/-- R36. Dla podstawowego kroku zegara o okresie n ≥ 6 kąt nie przekracza π/3. -/
theorem clock_cosine (n : ℕ) (hn : 6 ≤ n) : 1 / 2 ≤ Real.cos (2 * (π / n)) := by
  have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hθ : 2 * (π / n) ≤ π / 3 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp (by norm_num)]
    nlinarith [Real.pi_pos]
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hθ

/-- R36. Zakaz w standardowym próbkowaniu obowiązuje od n = 6 włącznie.
Okres dotyczy kroku wskazówki, sam sygnał może mieć krótszy okres. -/
theorem long_period (n : ℕ) (hn : 6 ≤ n) (b : ℝ) (u v : ℂ) :
    ¬ alternating (trace2 (rot (2 * (π / n))) b u v) :=
  no_six _ _ (rot_quadratic _) (clock_cosine n hn) b u v

/-- R36. Dowolny początek obserwacji i dowolny stały próg dają tę samą
klasę sygnałów. Zakaz dotyczy więc każdego okna sześciu kolejnych próbek. -/
theorem any_window (n : ℕ) (hn : 6 ≤ n) (b : ℝ) (u v : ℂ) (start : ℕ) (level : ℝ) :
    ¬ alternating (fun k => trace2 (rot (2 * (π / n))) b u v (start + k) - level) := by
  let z := rot (2 * (π / n))
  have hs : (fun k => trace2 z b u v (start + k) - level) =
      trace2 z (b - level) (u * z ^ start) (v * (z ^ 2) ^ start) := by
    funext k
    simp only [trace2, pow_add, mul_assoc]
    ring
  rw [hs]
  exact long_period n hn _ _ _

end Capacity

namespace FiveWords

open Capacity (trace2)

/-! ### R36. Interpolacja pięciu wartości w tym samym paśmie co w zakazie -/

/-- R36. Odczyt w pojedynczej fazie x na okręgu jednostkowym. -/
def readout (b : ℝ) (u v x : ℂ) : ℝ :=
  b + (u * x).re + (v * x ^ 2).re

/-- R36. W chwili k odczyt fazy zᵏ jest dokładnie sygnałem z twierdzenia o pojemności. -/
theorem trace_readout (z : ℂ) (b : ℝ) (u v : ℂ) (k : ℕ) :
    trace2 z b u v k = readout b u v (z ^ k) := by
  rw [trace2, readout, ← pow_mul, Nat.mul_comm, pow_mul]

/-- R36. Mnożenie przez ujemną drugą harmoniczną przesuwa stopnie
0, …, 4 do −2, …, 2. Część rzeczywista łączy przeciwne częstotliwości. -/
theorem recenter (x : ℂ) (hx : ‖x‖ = 1) (a₀ a₁ a₂ a₃ a₄ : ℂ) :
    ((a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4) *
      (starRingEnd ℂ x) ^ 2).re =
    readout a₂.re (a₃ + starRingEnd ℂ a₁) (a₄ + starRingEnd ℂ a₀) x := by
  have hxy : x * starRingEnd ℂ x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx, one_pow, Complex.ofReal_one]
  have hs : (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4) *
      (starRingEnd ℂ x) ^ 2 = a₂ + (a₃ * x + a₁ * starRingEnd ℂ x) +
        (a₄ * x ^ 2 + a₀ * (starRingEnd ℂ x) ^ 2) := by
    linear_combination
      (a₁ * starRingEnd ℂ x + (a₂ + a₃ * x + a₄ * x ^ 2) *
        (x * starRingEnd ℂ x + 1)) * hxy
  have hr (a t : ℂ) : (starRingEnd ℂ a * t).re = (a * starRingEnd ℂ t).re := by
    rw [← Complex.conj_re (starRingEnd ℂ a * t), map_mul, starRingEnd_self_apply]
  rw [hs]
  simp only [readout, add_mul, Complex.add_re, hr, map_pow]

/-- R36. Pięć dowolnych danych rzeczywistych na pięciu różnych węzłach
okręgu. Interpolujemy wartości yᵢ xᵢ² wielomianem stopnia najwyżej cztery. -/
theorem interpolate_five (x : Fin 5 → ℂ) (hinj : Function.Injective x)
    (hnorm : ∀ i, ‖x i‖ = 1) (y : Fin 5 → ℝ) :
    ∃ (b : ℝ) (u v : ℂ), ∀ i, readout b u v (x i) = y i := by
  let r (i : Fin 5) : ℂ := (y i : ℂ) * x i ^ 2
  let p := Lagrange.interpolate Finset.univ x r
  have hnodes : Set.InjOn x (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := hinj.injOn
  have hd : p.natDegree < 5 := by
    have h := Polynomial.natDegree_le_of_degree_le (Lagrange.degree_interpolate_le r hnodes)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact Nat.lt_succ_of_le h
  refine ⟨(p.coeff 2).re, p.coeff 3 + starRingEnd ℂ (p.coeff 1),
    p.coeff 4 + starRingEnd ℂ (p.coeff 0), fun i => ?_⟩
  have he : p.eval (x i) = r i :=
    Lagrange.eval_interpolate_at_node r hnodes (Finset.mem_univ i)
  have hp := Polynomial.eval_eq_sum_range' hd (x i)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, mul_one] at hp
  rw [← recenter (x i) (hnorm i), ← hp, he]
  dsimp only [r]
  rw [mul_assoc, ← mul_pow, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one, one_pow, mul_one,
    Complex.ofReal_re]

/-- R36. Wystarcza pięć kolejnych różnych faz. Nie wymagamy pierwotności
względem żadnego większego, z góry narzuconego okresu. -/
theorem five_samples (z : ℂ) (hu : ‖z‖ = 1) (ho : 5 ≤ orderOf z) (y : Fin 5 → ℝ) :
    ∃ (b : ℝ) (u v : ℂ), ∀ i : Fin 5, trace2 z b u v i.val = y i := by
  let x (i : Fin 5) := z ^ i.val
  have hi : Function.Injective x := by
    intro i j e
    exact Fin.ext ((IsPrimitiveRoot.orderOf z).pow_inj
      (lt_of_lt_of_le i.isLt ho) (lt_of_lt_of_le j.isLt ho) e)
  have hn (i : Fin 5) : ‖x i‖ = 1 := by
    dsimp only [x]
    rw [norm_pow, hu, one_pow]
  obtain ⟨b, u, v, h⟩ := interpolate_five x hi hn y
  exact ⟨b, u, v, fun i => (trace_readout z b u v i.val).trans (h i)⟩

/-- R36. Identyfikacja podstawowego mnożnika kroku π/n z obrotem o 2π/n. -/
theorem clock_step (n : ℕ) : phaseStep (π / n) = rot (2 * (π / n)) := by
  simpa only [pow_one, Nat.cast_one, one_mul] using phaseStep_pow_rot (π / n) 1

/-- R36. Dokładna realizacja dowolnych pięciu wartości dla każdego n ≥ 5. -/
theorem sampled_five (n : ℕ) (hn : 5 ≤ n) (y : Fin 5 → ℝ) :
    ∃ (b : ℝ) (u v : ℂ), ∀ i : Fin 5,
      trace2 (rot (2 * (π / n))) b u v i.val = y i := by
  apply five_samples
  · rw [axisRot_exp, Complex.norm_exp_ofReal_mul_I]
  · rw [← clock_step, sampled_order (by omega)]
    exact hn

/-- R36. Każda litera ma jednostkowy margines od progu zero. -/
def level (bit : Bool) : ℝ := if bit then 1 else -1

/-- R36. Jedno przygotowanie współczynników na zegarze 60 dla całego słowa.
Wymagamy równości z ±1, co implikuje poprawne znaki bez remisu. -/
def valid (word : Fin 5 → Bool) : Prop :=
  ∃ (b : ℝ) (u v : ℂ), ∀ i : Fin 5,
    trace2 (rot (2 * (π / 60))) b u v i.val = level (word i)

/-- R36. Wszystkie słowa długości pięć realizuje ten sam typ sygnału trace2
i ten sam krok, z doborem współczynników zależnym od słowa. -/
theorem complete (word : Fin 5 → Bool) : valid word := by
  simpa only [Nat.cast_ofNat, valid] using sampled_five 60 (by decide) (fun i => level (word i))

/-- R36. Każde słowo daje się odczytać także przy obu niezerowych
harmonicznych. W razie znikania współczynnika dodajemy do niego 1/4,
więc zapas od progu pozostaje co najmniej równy 1/2. -/
theorem both_harmonics (n : ℕ) (hn : 5 ≤ n) (word : Fin 5 → Bool) :
    ∃ (b : ℝ) (u v : ℂ), u ≠ 0 ∧ v ≠ 0 ∧ ∀ i : Fin 5,
      1 / 2 ≤ level (word i) * trace2 (rot (2 * (π / n))) b u v i.val := by
  obtain ⟨b, u, v, h⟩ := sampled_five n hn (fun i => level (word i))
  have shift (a : ℂ) : ∃ t : ℝ, (t = 0 ∨ t = 1 / 4) ∧ a + (t : ℂ) ≠ 0 := by
    by_cases ha : a = 0
    · exact ⟨1 / 4, .inr rfl, by rw [ha]; norm_num⟩
    · exact ⟨0, .inl rfl, by simpa only [Complex.ofReal_zero, add_zero] using ha⟩
  have bound (x : ℂ) (hx : ‖x‖ = 1) (t : ℝ) (ht : t = 0 ∨ t = 1 / 4) :
      -(1 / 4) ≤ t * x.re ∧ t * x.re ≤ 1 / 4 := by
    have h₀ := Complex.abs_re_le_norm x
    rw [hx] at h₀
    obtain ⟨hl, hr⟩ := abs_le.mp h₀
    rcases ht with rfl | rfl <;> constructor <;> linarith
  obtain ⟨t, ht, hu⟩ := shift u
  obtain ⟨s, hs, hv⟩ := shift v
  let z := rot (2 * (π / n))
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [axisRot_exp, Complex.norm_exp_ofReal_mul_I]
  refine ⟨b, u + t, v + s, hu, hv, fun i => ?_⟩
  have he : trace2 z b (u + t) (v + s) i.val =
      level (word i) + t * (z ^ i.val).re + s * ((z ^ 2) ^ i.val).re := by
    rw [← h i]
    dsimp only [z, trace2]
    simp only [add_mul, Complex.add_re, Complex.re_ofReal_mul]
    ring
  obtain ⟨htl, htr⟩ := bound (z ^ i.val) (by rw [norm_pow, hz, one_pow]) t ht
  obtain ⟨hsl, hsr⟩ := bound ((z ^ 2) ^ i.val) (by rw [norm_pow, norm_pow, hz, one_pow,
    one_pow]) s hs
  rw [he]
  cases word i <;> norm_num [level] <;> linarith

/-- R36. Zbiór słów realizowalnych ma dokładnie 32 elementy. -/
theorem count_valid : Nat.card {w : Fin 5 → Bool // valid w} = 32 := by
  let e : {w : Fin 5 → Bool // valid w} ≃ (Fin 5 → Bool) :=
    ⟨Subtype.val, fun w => ⟨w, complete w⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  decide

/-! ### R36. Jedna dynamika i jeden odczyt dla wszystkich przygotowań -/

/-- R36. Stan zawiera składową stałą i dwie pary amplitud. Kroki F mają
kąty w i 2w. Żaden parametr dynamiki nie zależy od słowa. -/
def motion (w : ℝ) (s : ℝ × SeedPair × SeedPair) : ℝ × SeedPair × SeedPair :=
  (s.1, F w s.2.1, F (2 * w) s.2.2)

/-- R36. Wspólny odczyt sumuje składową stałą i rzeczywiste rzuty obu wskazówek. -/
def observe (s : ℝ × SeedPair × SeedPair) : ℝ :=
  s.1 + (blochC s.2.1).re + (blochC s.2.2).re

/-- R36. Jawny związek odczytu dwóch wskazówek z klasą sygnałów trace2. -/
theorem observe_motion (w b : ℝ) (p r : SeedPair) (k : ℕ) :
    observe ((motion w)^[k] (b, p, r)) =
      trace2 (phaseStep w) b (blochC p) (blochC r) k := by
  have hm : (motion w)^[k] (b, p, r) = (b, (F w)^[k] p, (F (2 * w))^[k] r) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' (F w),
        Function.iterate_succ_apply' (F (2 * w))]
      rfl
  have hd : phaseStep (2 * w) = phaseStep w ^ 2 := by
    rw [phaseStep_pow_rot w 2, Nat.cast_ofNat]
    simpa only [pow_one, Nat.cast_one, one_mul] using phaseStep_pow_rot (2 * w) 1
  rw [hm]
  simp only [observe, iterate_F_blochC, hd, trace2]
  rw [mul_comm _ (blochC p), mul_comm _ (blochC r)]

/-- R36. Całe słowo można przygotować w stanie początkowym przy stałej
obserwacji i stałym kroku. Dopuszczamy dowolne amplitudy dwóch par i wyraz
stały. Nie zakładamy normalizacji par ani operacji przełączania liter. -/
theorem prepared_start (word : Fin 5 → Bool) :
    ∃ s : ℝ × SeedPair × SeedPair, ∀ i : Fin 5,
      observe ((motion (π / 60))^[i.val] s) = level (word i) := by
  have dial (z : ℂ) : ∃ p : SeedPair, blochC p = z := by
    refine ⟨((z + 1) / 2, (z - 1) / 2), ?_⟩
    dsimp only [blochC]
    rw [show (z + 1) / 2 - (z - 1) / 2 = 1 by ring, star_one, mul_one]
    ring
  obtain ⟨b, u, v, h⟩ := complete word
  obtain ⟨p, hp⟩ := dial u
  obtain ⟨r, hr⟩ := dial v
  have hz : phaseStep (π / 60) = rot (2 * (π / 60)) := by
    simpa only [Nat.cast_ofNat] using clock_step 60
  refine ⟨(b, p, r), fun i => ?_⟩
  rw [observe_motion, hp, hr, hz, h]

end FiveWords

namespace Capacity

/-- R36. Pełne kryterium realizacji sześciu wartości dla n ≥ 5.
Po ustaleniu pierwszych pięciu wartości szósta jest wymuszona.
Chodzi o wartości sygnału, nie o jednoznaczność na podstawie samych znaków. -/
theorem six_samples_iff (n : ℕ) (hn : 5 ≤ n) (y : ℕ → ℝ) :
    (∃ (b : ℝ) (u v : ℂ), ∀ k < 6, trace2 (rot (2 * (π / n))) b u v k = y k) ↔
    let c := Real.cos (2 * (π / n))
    y 5 = y 0 + weight c * (y 4 - y 1) + (2 * c * weight c) * (y 2 - y 3) := by
  have eq (b : ℝ) (u v : ℂ)
      (h : ∀ k < 5, trace2 (rot (2 * (π / n))) b u v k = y k) :
      trace2 (rot (2 * (π / n))) b u v 5 =
        let c := Real.cos (2 * (π / n))
        y 0 + weight c * (y 4 - y 1) + (2 * c * weight c) * (y 2 - y 3) := by
    have he := recurrence _ _ (rot_quadratic (2 * (π / n))) b u v
    dsimp only at he
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide)] at he
    linear_combination -he
  constructor
  · rintro ⟨b, u, v, h⟩
    exact (h 5 (by decide)).symm.trans (eq b u v (fun k hk => h k (by omega)))
  · intro h
    obtain ⟨b, u, v, h₅⟩ := FiveWords.sampled_five n hn (fun i => y i.val)
    have he (k : ℕ) (hk : k < 5) : trace2 (rot (2 * (π / n))) b u v k = y k :=
      h₅ ⟨k, hk⟩
    refine ⟨b, u, v, fun k hk => ?_⟩
    by_cases hlt : k < 5
    · exact he k hlt
    · have ek : k = 5 := by omega
      rw [ek]
      exact (eq b u v he).trans h.symm

end Capacity

end SeedCore.L2_HistoryCoding240
end

noncomputable section

namespace SeedCore.L2_HistoryCoding240.Switch

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60 SeedCore.L1_GeometricExtremaToClock SeedCore.L2_Memory240

/-! ### R86, R87, R90, R96. Kierunki i wspólne przełączniki dwóch bitów -/

/-- R86–R96. Kolejność współrzędnych SEED to (X, Im C, Re C). -/
abbrev P := ℝ × ℝ × ℝ

/-- R86, R87. Jednostkowy promień kierunku, bez warunku na nachylenie osi. -/
def unit (p : P) : Prop := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1

/-- R90, R96. Dziedzina próby dla polecenia wywoływanego w 0 i w k. -/
def trial (g : SeedPair → SeedPair) (p : HistoryBits → SeedPair) (k : ℕ) (u : SeedPair) : Prop :=
  ∃ i, u = p i ∨ u = g^[k] (p i)

/-- R90, R96. Jedna mapa a zachowuje normy w próbie i interwały równonormowych
par z próby, również między chwilami. W obu chwilach realizuje f na kierunkach. -/
def writes (g : SeedPair → SeedPair) (p : HistoryBits → SeedPair) (k : ℕ)
    (a : SeedPair → SeedPair) (f : HistoryBits → HistoryBits) : Prop :=
  (∀ u, trial g p k u → normSq (a u) = normSq u) ∧
  (∀ u v, trial g p k u → trial g p k v → normSq u = normSq v →
    scalarInterval (a u) (a v) = scalarInterval u v) ∧
  (∀ i, direction (a (p i)) = direction (p (f i))) ∧
  (∀ i, direction (a (g^[k] (p i))) = direction (g^[k] (p (f i))))

/-- R90, R92. Globalna izometria par spełnia część metryczną warunku zapisu. -/
theorem writes_of_preservesPair {g a : SeedPair → SeedPair} {p : HistoryBits → SeedPair}
    {k : ℕ} {f : HistoryBits → HistoryBits} (iso : PreservesPair a)
    (start : ∀ i, direction (a (p i)) = direction (p (f i)))
    (later : ∀ i, direction (a (g^[k] (p i))) = direction (g^[k] (p (f i)))) :
    writes g p k a f :=
  ⟨fun u _ => iso.1 u, fun u v _ _ _ => iso.2 u v, start, later⟩

/-- R86, R87, R96. Spośród trzech liczb dwie mają nieujemny iloczyn. -/
theorem signs (a b c : ℝ) : 0 ≤ a*b ∨ 0 ≤ a*c ∨ 0 ≤ b*c := by
  by_contra! h
  have neg := mul_neg_of_neg_of_pos h.1 (mul_pos_of_neg_of_neg h.2.1 h.2.2)
  have eq : a*b * (a*c * (b*c)) = (a*b*c)^2 := by ring
  rw [eq] at neg
  exact (sq_nonneg _).not_gt neg

/-- R86, R87, R96. Dwa różne słowa z tej samej półprzestrzeni wymienia
jeden z przełączników lub ich złożenie. -/
theorem sign_exchange (x : HistoryBits → ℝ) :
    ∃ (i j : HistoryBits) (f : HistoryBits → HistoryBits), i ≠ j ∧ 0 ≤ x i * x j ∧
      (f = flipA ∨ f = flipB ∨ f = flipAB) ∧ f i = j ∧ f j = i := by
  rcases signs (x (false,false)) (x (true,false)) (x (false,true)) with h | h | h
  · exact ⟨(false,false), (true,false), flipA, by decide, h, .inl rfl, rfl, rfl⟩
  · exact ⟨(false,false), (false,true), flipB, by decide, h, .inr (.inl rfl), rfl, rfl⟩
  · exact ⟨(true,false), (false,true), flipAB, by decide, h, .inr (.inr rfl), rfl, rfl⟩

/-! ### R86. Cztery odczyty na jednym otwartym półokręgu -/

/-- R86. Po ustaleniu wspólnego kąta jako zera moduł C jest dodatni i może się zmieniać. -/
def upper (p : P) : Prop := unit p ∧ p.2.1 = 0 ∧ 0 < p.2.2

/-- R86. Zachowanie kwadratów odległości przez zmianę etykiet w jednej chwili. -/
def atOneTime (p : HistoryBits → P) (f : HistoryBits → HistoryBits) : Prop :=
  ∀ i j, d2 (p (f i)) (p (f j)) = d2 (p i) (p j)

/-- R86. Na przekroju o zerowej części urojonej wystarczą współrzędne X i Re C. -/
theorem chord (p q : P) (hp : upper p) (hq : upper q) :
    d2 p q = 2 - 2 * (p.1*q.1 + p.2.2*q.2.2) := by
  obtain ⟨hu,hy,_⟩ := hp
  obtain ⟨hv,hy',_⟩ := hq
  unfold unit at hu hv
  unfold d2
  rw [hy] at hu ⊢
  rw [hy'] at hv ⊢
  linear_combination hu + hv

/-- R86. Równe rzuty na niezerową oś i zgodny znak rzutu poprzecznego
wyznaczają ten sam punkt okręgu. -/
theorem upper_unique {p q : P} (hu : upper p) (hv : upper q) {x z : ℝ} (hz : 0 < z)
    (proj : x*p.1 + z*p.2.2 = x*q.1 + z*q.2.2)
    (side : 0 ≤ (z*p.1 - x*p.2.2) * (z*q.1 - x*q.2.2)) : p = q := by
  obtain ⟨hp,hy,_⟩ := hu
  obtain ⟨hq,hy',_⟩ := hv
  unfold unit at hp hq
  rw [hy] at hp
  rw [hy'] at hq
  have sqr : (z*p.1 - x*p.2.2)^2 = (z*q.1 - x*q.2.2)^2 := by
    linear_combination (x^2 + z^2) * (hp - hq) -
      (x*p.1 + z*p.2.2 + (x*q.1 + z*q.2.2)) * proj
  have perp : z*p.1 - x*p.2.2 = z*q.1 - x*q.2.2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqr with h | h
    · exact h
    · rw [h] at side ⊢
      nlinarith only [side, sq_nonneg (z*q.1 - x*q.2.2)]
  have live : x^2 + z^2 ≠ 0 := by positivity
  refine Prod.ext (mul_left_cancel₀ live ?_) (Prod.ext (hy.trans hy'.symm)
    (mul_left_cancel₀ live ?_))
  · linear_combination x * proj + z * perp
  · linear_combination z * proj - x * perp

/-- R86. Dwie niezależne izometrie na otwartym półokręgu wymuszają powtórzenie
punktu. Rzut na sumę czterech kierunków jest stały, a suma ma dodatnią składową Re C. -/
theorem one_angle (p : HistoryBits → P) (up : ∀ i, upper (p i))
    (a : atOneTime p flipA) (b : atOneTime p flipB) : ¬ Function.Injective p := by
  let x := ∑ i, (p i).1
  let z := ∑ i, (p i).2.2
  have hz : 0 < z := Finset.sum_pos (fun i _ => (up i).2.2) Finset.univ_nonempty
  obtain ⟨i,j,f,ne,side,hf,hi,_⟩ := sign_exchange (fun i => z*(p i).1 - x*(p i).2.2)
  have iso : atOneTime p f := by
    rcases hf with rfl | rfl | rfl
    · exact a
    · exact b
    · exact fun u v => (b (flipA u) (flipA v)).trans (a u v)
  have inv : Function.Involutive f := by
    rcases hf with rfl | rfl | rfl <;> intro t <;> simp [flipA, flipB, flipAB]
  intro inj
  apply ne
  apply inj
  refine upper_unique (up i) (up j) hz ?_ side
  simp only [x, z, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv (Function.Involutive.toPerm f inv) _ _ ?_
  intro t
  change _ = (p (f t)).1 * (p j).1 + (p (f t)).2.2 * (p j).2.2
  have h := iso t i
  rw [hi, chord _ _ (up _) (up _), chord _ _ (up _) (up _)] at h
  linarith only [h]

/-- R86. Dwa poziomy o różnych dodatnich długościach C i oba znaki X. -/
def loose (b : HistoryBits) : P :=
  ((if b.1 then -1 else 1) * (if b.2 then 4/5 else 3/5), 0, if b.2 then 3/5 else 4/5)

/-- R86. Progi rozdzielają znaki X oraz dwa poziomy długości C. -/
def readLoose (p : P) : HistoryBits := (decide (p.1 < 0), decide (p.2.2 < 7/10))

/-- R86. Sam wspólny kąt dopuszcza cztery rozróżnialne słowa. -/
theorem four_loose (b : HistoryBits) : upper (loose b) ∧ readLoose (loose b) = b := by
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> norm_num [upper, unit, loose, readLoose]

/-- R86. Przełączenie drugiego bitu zmienia kwadrat cięciwy poziomej. -/
theorem changed_interval :
    d2 (loose (false,false)) (loose (true,false)) = 36/25 ∧
    d2 (loose (false,true)) (loose (true,true)) = 64/25 := by
  norm_num [d2, loose]

/-! ### R87. Test między chwilami i oszacowanie błędu -/

/-- R87. Półobrót tarczy zachowuje składową osiową. -/
def half (p : P) : P := (p.1, -p.2.1, -p.2.2)

/-- R87. Mnożenie C przez i przy wspólnym mnożniku e osi X. -/
def turn (e : ℝ) (p : P) : P := (e*p.1, p.2.2, -p.2.1)

/-- R87. Dwie ćwiartki dają półobrót przy obu znakach osi. -/
theorem turn_twice {e : ℝ} (he : e^2 = 1) (p : P) : turn e (turn e p) = half p := by
  simp [turn, half, ← mul_assoc, ← sq, he]

/-- R87. Iloczyn skalarny składowych poprzecznych. -/
def dot (p q : P) := p.2.1*q.2.1 + p.2.2*q.2.2

/-- R87. Wyznacznik w kolejności (Im C, Re C). -/
def det (p q : P) := p.2.1*q.2.2 - p.2.2*q.2.1

/-- R87. Porównanie dwóch cięciw między chwilami dla stałych etykiet. -/
def selfError (e : ℝ) (p q : P) := |d2 p (turn e p) - d2 q (turn e q)|

/-- R87. Porównanie dwóch cięciw między chwilami po wymianie etykiet. -/
def pairError (e : ℝ) (p q : P) := |d2 p (turn e q) - d2 q (turn e p)|

/-- R87. Na przekątnej błąd mierzy różnicę kwadratów osi. -/
theorem lag_self {e : ℝ} (he : e^2 = 1) {p q : P} (hu : unit p) (hv : unit q) :
    selfError e p q = 2 * |p.1^2 - q.1^2| := by
  have h : d2 p (turn e p) - d2 q (turn e q) = -2 * e * (p.1^2 - q.1^2) := by
    unfold unit at hu hv
    simp only [d2, turn]
    linear_combination 2 * (hu - hv) + (p.1^2 - q.1^2) * he
  have u : |e| = 1 := by rcases sq_eq_one_iff.mp he with rfl | rfl <;> norm_num
  rw [selfError, h, abs_mul, abs_mul, u]
  norm_num

/-- R87. Odwrócenie porządku słów wydobywa wyznacznik. -/
theorem lag_cross {e : ℝ} (he : e^2 = 1) (p q : P) :
    pairError e p q = 4 * |det p q| := by
  have h : d2 p (turn e q) - d2 q (turn e p) = -4 * det p q := by
    simp only [d2, turn, det]
    linear_combination (q.1^2 - p.1^2) * he
  rw [pairError, h, abs_mul]
  norm_num

/-- R87. Tożsamość Grama w płaszczyźnie poprzecznej ogranicza mniejszy kwadrat promienia. -/
theorem square_lower (p q : P) :
    min (p.2.1^2 + p.2.2^2) (q.2.1^2 + q.2.2^2) ≤ |dot p q| + |det p q| := by
  have gram : (p.2.1^2 + p.2.2^2) * (q.2.1^2 + q.2.2^2) = dot p q ^ 2 + det p q ^ 2 := by
    unfold dot det
    ring
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (p.2.1^2 + p.2.2^2) * (q.2.1^2 + q.2.2^2) := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)
    _ = dot p q ^ 2 + det p q ^ 2 := gram
    _ ≤ _ := by
      rw [add_sq, sq_abs, sq_abs]
      linarith only [mul_nonneg (abs_nonneg (dot p q)) (abs_nonneg (det p q))]

/-- R87. Dla zgodnych znaków osi różnica kwadratów kontroluje kwadrat różnicy. -/
theorem same_side {x y : ℝ} (h : 0 ≤ x*y) : (x-y)^2 ≤ |x^2-y^2| := by
  have le : |x-y| ≤ |x+y| := sq_le_sq.mp (by linarith only [h])
  calc
    (x-y)^2 = |x-y| * |x-y| := by rw [← sq, sq_abs]
    _ ≤ |x-y| * |x+y| := mul_le_mul_of_nonneg_left le (abs_nonneg _)
    _ = |x^2-y^2| := by rw [← abs_mul, show (x-y)*(x+y) = x^2-y^2 by ring]

/-- R87. Dla dwóch punktów na wspólnej półsferze test ćwierćobrotu ogranicza
mniejszą cięciwę kwadratową na starcie lub po półobrocie drugiego punktu. -/
theorem stability {e : ℝ} (he : e^2 = 1) {p q : P} (hu : unit p) (hv : unit q)
    (side : 0 ≤ p.1*q.1) :
    min (d2 p q) (d2 p (half q)) ≤ selfError e p q + pairError e p q / 2 := by
  rw [lag_self he hu hv, lag_cross he]
  have sum : p.2.1^2 + p.2.2^2 + (q.2.1^2 + q.2.2^2) =
      2 * min (p.2.1^2 + p.2.2^2) (q.2.1^2 + q.2.2^2) + |p.1^2 - q.1^2| := by
    unfold unit at hu hv
    rcases le_total (p.2.1^2 + p.2.2^2) (q.2.1^2 + q.2.2^2) with h | h
    · rw [min_eq_left h, abs_of_nonneg (by linarith only [h, hu, hv])]
      linarith only [hu, hv]
    · rw [min_eq_right h, abs_of_nonpos (by linarith only [h, hu, hv])]
      linarith only [hu, hv]
  have lower := square_lower p q
  have axis := same_side side
  rw [min_le_iff]
  rcases le_total 0 (dot p q) with h | h
  · left
    rw [abs_of_nonneg h] at lower
    unfold dot at lower
    unfold d2
    linarith only [lower, axis, sum]
  · right
    rw [abs_of_nonpos h] at lower
    unfold dot at lower
    simp only [d2, half]
    linarith only [lower, axis, sum]

/-- R87. Uchyb jednego polecenia we wszystkich porównaniach między 0 i ćwiartką. -/
def gate (e : ℝ) (p : HistoryBits → P) (f : HistoryBits → HistoryBits) (η : ℝ) : Prop :=
  ∀ i j, |d2 (p (f i)) (turn e (p (f j))) - d2 (p i) (turn e (p j))| ≤ η

/-- R87. Błędy złożonych poleceń sumują się w oszacowaniu. -/
theorem gate_comp {p : HistoryBits → P} {e s t : ℝ} {f g : HistoryBits → HistoryBits}
    (a : gate e p f s) (b : gate e p g t) : gate e p (g ∘ f) (s+t) := by
  intro i j
  rw [add_comm s t]
  exact (abs_sub_le _ (d2 (p (f i)) (turn e (p (f j)))) _).trans
    (add_le_add (b (f i) (f j)) (a i j))

/-- R87. Wymiana pary etykiet kontroluje jednocześnie oba błędy testu. -/
theorem swapped {p : HistoryBits → P} {e s : ℝ} {f : HistoryBits → HistoryBits}
    (he : e^2 = 1) (hu : ∀ i, unit (p i)) (g : gate e p f s) (i j : HistoryBits)
    (hi : f i = j) (hj : f j = i) (side : 0 ≤ (p i).1 * (p j).1) :
    min (d2 (p i) (p j)) (d2 (p i) (half (p j))) ≤ 3*s/2 := by
  have diag := g j j
  have cross := g j i
  rw [hj] at diag
  rw [hj, hi] at cross
  refine (stability he (hu i) (hu j) side).trans ?_
  unfold selfError pairError
  linarith only [diag, cross]

/-- R87. Dwa przełączniki o uchybie η wymuszają parę o kwadracie cięciwy
co najwyżej 3η na starcie lub po półobrocie. -/
theorem two_switch_bound {p : HistoryBits → P} {e η : ℝ} (he : e^2 = 1)
    (hu : ∀ i, unit (p i)) (a : gate e p flipA η) (b : gate e p flipB η) :
    ∃ i j, i ≠ j ∧ min (d2 (p i) (p j)) (d2 (p i) (half (p j))) ≤ 3*η := by
  obtain ⟨i,j,f,ne,side,hf,hi,hj⟩ := sign_exchange (fun i => (p i).1)
  have nonneg : 0 ≤ η := (abs_nonneg _).trans (a i j)
  have h : gate e p f (η + η) := by
    rcases hf with rfl | rfl | rfl
    · exact fun u v => (a u v).trans (le_add_of_nonneg_right nonneg)
    · exact fun u v => (b u v).trans (le_add_of_nonneg_right nonneg)
    · change gate e p (flipB ∘ flipA) (η + η)
      exact gate_comp a b
  refine ⟨i,j,ne,?_⟩
  linarith only [swapped he hu h i j hi hj side]

/-- R87. Zerowy kwadrat cięciwy identyfikuje kierunek we wszystkich trzech współrzędnych. -/
theorem chord_zero {p q : P} (d : d2 p q ≤ 0) : p = q := by
  unfold d2 at d
  have hx := sq_nonneg (p.1 - q.1)
  have hy := sq_nonneg (p.2.1 - q.2.1)
  have hz := sq_nonneg (p.2.2 - q.2.2)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith only [d, hx, hy, hz]

/-- R87. Przy zerowym uchybie jeden czytnik kierunku nie rozpoznaje wszystkich
słów zarówno w 0, jak i po półobrocie. -/
theorem no_two_switches {p : HistoryBits → P} {e : ℝ} (he : e^2 = 1)
    (hu : ∀ i, unit (p i)) (a : gate e p flipA 0) (b : gate e p flipB 0)
    (read : P → HistoryBits) : ¬ ∀ i, read (p i) = i ∧ read (half (p i)) = i := by
  intro stable
  obtain ⟨i,j,ne,h⟩ := two_switch_bound he hu a b
  rw [mul_zero, min_le_iff] at h
  apply ne
  rcases h with h | h
  · exact (stable i).1.symm.trans ((congrArg read (chord_zero h)).trans (stable j).1)
  · exact (stable i).1.symm.trans ((congrArg read (chord_zero h)).trans (stable j).2)

/-! ### R90, R96. Dwie operacje przy dowolnym obrocie tarczy -/

/-- R90, R96. Mnożenie X przez s i C przez c + it w konwencji SEED. -/
def roll (s c t : ℝ) (p : P) : P := (s*p.1, c*p.2.1 + t*p.2.2, c*p.2.2 - t*p.2.1)

/-- R90, R96. Porównanie różnych chwil zawiera część symetryczną i wyznacznik. -/
theorem lag_formula {s c t : ℝ} (hs : s^2 = 1) (hc : c^2 + t^2 = 1)
    {p q : P} (hu : unit p) (hv : unit q) :
    d2 p (roll s c t q) = 2 - 2*s*p.1*q.1 - 2*c*dot p q - 2*t*det p q := by
  unfold unit at hu hv
  simp only [d2, roll, dot, det]
  linear_combination hu + hv + q.1^2 * hs + (q.2.1^2 + q.2.2^2) * hc

/-- R90, R96. Przy niezerowej części urojonej obrotu przekątna wyznacza X²,
a porównanie krzyżowe zeruje wyznacznik. R87 stosuje się wtedy z zerowym błędem. -/
theorem swap_rigid {s c t : ℝ} (hs : s^2 = 1) (hc : c^2 + t^2 = 1) (ht : t ≠ 0)
    {p q : P} (hu : unit p) (hv : unit q) (side : 0 ≤ p.1*q.1)
    (diag : d2 p (roll s c t p) = d2 q (roll s c t q))
    (cross : d2 p (roll s c t q) = d2 q (roll s c t p)) : p = q ∨ p = half q := by
  rw [lag_formula hs hc hu hu, lag_formula hs hc hv hv] at diag
  rw [lag_formula hs hc hu hv, lag_formula hs hc hv hu] at cross
  have diff : s - c ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at hs
    exact ht (sq_eq_zero_iff.mp (by linarith only [hs, hc]))
  have axis : p.1^2 = q.1^2 := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (s-c)*(p.1^2-q.1^2) = 0 from ?_)).resolve_left diff
    unfold dot det at diag
    unfold unit at hu hv
    linear_combination -diag / 2 - c * (hu - hv)
  have flat : det p q = 0 := by
    refine (mul_eq_zero.mp (show t * det p q = 0 from ?_)).resolve_left ht
    unfold dot det at cross
    unfold det
    linear_combination -cross / 4
  have h := stability hs hu hv side
  rw [lag_self hs hu hv, lag_cross hs, axis, flat, sub_self, abs_zero,
    mul_zero, mul_zero, zero_div, add_zero, min_le_iff] at h
  exact h.imp chord_zero chord_zero

/-- R90, R96. Zmiana słów zachowuje wszystkie porównania między dwiema chwilami. -/
def matchLag (p : HistoryBits → P) (r : P → P) (f : HistoryBits → HistoryBits) : Prop :=
  ∀ i j, d2 (p (f i)) (r (p (f j))) = d2 (p i) (r (p j))

/-- R90, R96. Gdy obrót nie jest rzeczywisty, dwa dokładne przełączniki wymuszają
kolizję w chwili początkowej lub po półobrocie drugiego kierunku. -/
theorem paired {s c t : ℝ} (hs : s^2 = 1) (hc : c^2 + t^2 = 1) (ht : t ≠ 0)
    {p : HistoryBits → P} (hu : ∀ i, unit (p i))
    (a : matchLag p (roll s c t) flipA) (b : matchLag p (roll s c t) flipB) :
    ∃ i j, i ≠ j ∧ (p i = p j ∨ p i = half (p j)) := by
  obtain ⟨i,j,f,ne,side,hf,hi,hj⟩ := sign_exchange (fun i => (p i).1)
  have iso : matchLag p (roll s c t) f := by
    rcases hf with rfl | rfl | rfl
    · exact a
    · exact b
    · exact fun u v => (b (flipA u) (flipA v)).trans (a u v)
  have diag := iso j j
  have cross := iso j i
  rw [hj] at diag
  rw [hj, hi] at cross
  exact ⟨i,j,ne,swap_rigid hs hc ht (hu i) (hu j) side diag cross⟩

/-! ### R90, R96. Przejście od amplitud do obserwowanych historii -/

/-- R90, R96. Jednostkowy stan daje jednostkowy kierunek. -/
theorem unit_ray {u : SeedPair} (h : normSq u = 1) : unit (direction u) := by
  have r := bloch_radius_identity u
  rw [h, Complex.sq_norm, Complex.normSq_apply] at r
  simp only [direction, unit]
  linarith only [r]

/-- R90, R96. Kwadrat odległości w trzech współrzędnych jest cięciwą SEED. -/
theorem d2_chord (u v : SeedPair) : d2 (direction u) (direction v) = chordSq u v := by
  simp only [direction, d2, chordSq, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

/-- R86. Wersja dla rzeczywistych stanów SEED o wspólnej orientacji z tarczy.
Każdy dodatni moduł r można wybrać osobno. Wyzerowanie kąta zachowuje wszystkie d2. -/
theorem one_angle_ray (p : HistoryBits → SeedPair) (hu : ∀ i, normSq (p i) = 1)
    (z : ℂ) (hz : ‖z‖ = 1)
    (angle : ∀ i, ∃ r : ℝ, 0 < r ∧ blochC (p i) = (r : ℂ) * z)
    (a : atOneTime (fun i => direction (p i)) flipA)
    (b : atOneTime (fun i => direction (p i)) flipB) :
    ¬ Function.Injective (fun i => direction (p i)) := by
  choose r hr hc using angle
  let q : HistoryBits → P := fun i => (blochX (p i), 0, r i)
  have up (i : HistoryBits) : upper (q i) := by
    have e := bloch_radius_identity (p i)
    rw [hu, hc, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at e
    refine ⟨?_,rfl,hr i⟩
    simpa [unit, q] using e
  have eq (i j : HistoryBits) : d2 (q i) (q j) = d2 (direction (p i)) (direction (p j)) := by
    rw [d2_chord, chordSq, hc, hc, ← sub_mul, ← Complex.ofReal_sub, norm_mul, hz,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [q, d2]
  have transfer (f : HistoryBits → HistoryBits)
      (iso : atOneTime (fun i => direction (p i)) f) : atOneTime q f := by
    intro i j
    rw [eq, eq]
    exact iso i j
  intro inj
  apply one_angle q up (transfer flipA a) (transfer flipB b)
  intro i j h
  apply inj
  apply chord_zero
  dsimp only
  rw [← eq, h]
  simp [d2]

/-- R90, R96. Dla równych norm kwadrat odległości jest skalarnym interwałem. -/
theorem same_interval (u v : SeedPair) (h : normSq u = normSq v) :
    d2 (direction u) (direction v) = scalarInterval u v := by
  rw [d2_chord, chord_interval, h, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]

/-- R90, R92. Alternatywny warunek wystarczający na zapis wykorzystuje bezpośrednio
zachowanie norm i rzeczywistych odległości kierunków na dziedzinie próby. -/
theorem writes_of_d2 {g a : SeedPair → SeedPair} {p : HistoryBits → SeedPair}
    {k : ℕ} {f : HistoryBits → HistoryBits}
    (hn : ∀ u, trial g p k u → normSq (a u) = normSq u)
    (iso : ∀ u v, trial g p k u → trial g p k v → normSq u = normSq v →
      d2 (direction (a u)) (direction (a v)) = d2 (direction u) (direction v))
    (start : ∀ i, direction (a (p i)) = direction (p (f i)))
    (later : ∀ i, direction (a (g^[k] (p i))) = direction (g^[k] (p (f i)))) :
    writes g p k a f := by
  refine ⟨hn, ?_, start, later⟩
  intro u v tu tv h
  have eq : normSq (a u) = normSq (a v) := by rw [hn u tu, hn v tv, h]
  rw [← same_interval _ _ eq, ← same_interval _ _ h, iso u v tu tv h]

/-- R90, R92. Jeżeli a realizuje na próbie izometrię trzech rzeczywistych
współrzędnych ustalającą zero, to z tożsamości promienia wynika zachowanie norm.
Podniesienie a do stanów jest dane, a jego fazy pozostają dowolne. -/
theorem writes_of_direction_isometry {g a : SeedPair → SeedPair}
    {p : HistoryBits → SeedPair} {k : ℕ} {f : HistoryBits → HistoryBits}
    (r : P → P) (fix : r 0 = 0) (iso : ∀ x y, d2 (r x) (r y) = d2 x y)
    (lift : ∀ u, trial g p k u → direction (a u) = r (direction u))
    (start : ∀ i, r (direction (p i)) = direction (p (f i)))
    (later : ∀ i, r (direction (g^[k] (p i))) = direction (g^[k] (p (f i)))) :
    writes g p k a f := by
  apply writes_of_d2
  · intro u tu
    have radius (v : SeedPair) : d2 (direction v) 0 = normSq v ^ 2 := by
      rw [← bloch_radius_identity, Complex.sq_norm, Complex.normSq_apply]
      simp only [d2, direction, Prod.fst_zero, Prod.snd_zero, sub_zero]
      ring
    apply (sq_eq_sq₀ (by unfold normSq; positivity) (by unfold normSq; positivity)).mp
    rw [← radius, ← radius, lift u tu]
    simpa only [fix] using iso (direction u) 0
  · intro u v tu tv _
    rw [lift u tu, lift v tv, iso]
  · intro i
    exact (lift _ ⟨i,.inl rfl⟩).trans (start i)
  · intro i
    exact (lift _ ⟨i,.inr rfl⟩).trans (later i)

/-- R90, R96. Zapis jednym poleceniem w 0 i k daje zachowanie porównań
między chwilami, w tym dla dwóch różnych słów. -/
theorem mapLag {g a : SeedPair → SeedPair} {p : HistoryBits → SeedPair} {k : ℕ}
    {f : HistoryBits → HistoryBits} {r : P → P} (w : writes g p k a f)
    (hu : ∀ i, normSq (p i) = 1) (step : ∀ u, direction (g^[k] u) = r (direction u))
    (pres : ∀ u j, normSq (g^[j] u) = normSq u) :
    matchLag (fun i => direction (p i)) r f := by
  intro i j
  have ti : trial g p k (p i) := ⟨i,.inl rfl⟩
  have tj : trial g p k (g^[k] (p j)) := ⟨j,.inr rfl⟩
  have eq : normSq (p i) = normSq (g^[k] (p j)) := by rw [pres, hu, hu]
  have eq' : normSq (a (p i)) = normSq (a (g^[k] (p j))) := by
    rw [w.1 _ ti, w.1 _ tj, eq]
  dsimp only
  rw [← step, ← step, ← w.2.2.1, ← w.2.2.2, same_interval _ _ eq',
    same_interval _ _ eq, w.2.1 _ _ ti tj eq]

/-- R90, R96. Klasa dopuszczalna wyznacza jeden znak dla wszystkich stanów.
Obie gałęzie Q i F są dozwolone. -/
theorem axis_sign {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) :
    ∃ e : ℝ, e^2 = 1 ∧ ∀ u, blochX (g u) = e * blochX u := by
  rcases two_branches adm.1 adm.2 with h | h
  · refine ⟨1, by norm_num, fun u => ?_⟩
    rw [one_mul, ← Q_fixes_blochX w u]
    exact congrArg Prod.fst (h u)
  · refine ⟨-1, by norm_num, fun u => ?_⟩
    rw [neg_one_mul, ← F_negates_blochX w u]
    exact congrArg Prod.fst (h u)

/-- R90, R96. Wspólny mnożnik osi oraz faza tarczy iterują się dla całej klasy. -/
theorem iter_read {g : SeedPair → SeedPair} {w e : ℝ} (adm : Admissible g w)
    (axis : ∀ u, blochX (g u) = e * blochX u) (k : ℕ) (u : SeedPair) :
    blochX (g^[k] u) = e^k * blochX u ∧
    blochC (g^[k] u) = (phaseStep w)^k * blochC u ∧
    normSq (g^[k] u) = normSq u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', axis, adm.2, adm.1.1, ih.1, ih.2.1, ih.2.2,
      pow_succ' e k, pow_succ' (phaseStep w) k, phaseStep, mul_assoc, mul_assoc]
    exact ⟨rfl, rfl, rfl⟩

/-- R90, R96. Po k krokach działanie na kierunku jest rzeczywistą mapą roll. -/
theorem iter_direction {g : SeedPair → SeedPair} {w e : ℝ} (adm : Admissible g w)
    (axis : ∀ u, blochX (g u) = e * blochX u) (k : ℕ) (u : SeedPair) :
    direction (g^[k] u) =
      roll (e^k) ((phaseStep w)^k).re ((phaseStep w)^k).im (direction u) := by
  obtain ⟨hx,hc,_⟩ := iter_read adm axis k u
  simp only [direction, roll, hx, hc, Complex.mul_re, Complex.mul_im]

/-- R90, R96. Równe kierunki początkowe dają równe całe historie kierunków.
Czytnik nie otrzymuje chwili startu ani fazy amplitud. -/
theorem record_eq {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    {u v : SeedPair} (h : direction u = direction v) : record g u = record g v := by
  obtain ⟨_,_,axis⟩ := axis_sign adm
  funext k
  rw [record, record, iter_direction adm axis, iter_direction adm axis, h]

/-- R90, R96. Dowolny k-takt na tarczy leży na okręgu jednostkowym. -/
theorem phase_unit (w : ℝ) (k : ℕ) : ‖phaseStep w ^ k‖ = 1 := by
  have rexp : rot w = Complex.exp (w * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    unfold rot
    ring
  rw [phaseStep, norm_pow, norm_pow, rexp, Complex.norm_exp_ofReal_mul_I, one_pow, one_pow]

/-- R90, R96. Parzysta liczba kroków z mnożnikiem tarczy −1 realizuje półobrót
kierunku przy obu znakach osi, również dla stanów nienormalizowanych. -/
theorem half_of_even {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    {n : ℕ} (even : Even n) (angle : (phaseStep w)^n = -1) (u : SeedPair) :
    direction (g^[n] u) = half (direction u) := by
  obtain ⟨e,he,axis⟩ := axis_sign adm
  have en : e^n = 1 := by
    obtain ⟨j,rfl⟩ := even
    rw [← two_mul, pow_mul, he, one_pow]
  obtain ⟨hx,hc,_⟩ := iter_read adm axis n u
  simp only [direction, half, hx, hc, angle, en, one_mul, neg_one_mul, Complex.neg_im,
    Complex.neg_re]

/-- R90, R96. Ogólna przeszkoda dla drugiej chwili zapisu. Czytnik dostaje
jedynie historię kierunków od 0 lub od m, gdzie m realizuje półobrót. -/
theorem nonreal_limit {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    {k m : ℕ} (away : ((phaseStep w)^k).im ≠ 0)
    (opposite : ∀ u, direction (g^[m] u) = half (direction u))
    (p : HistoryBits → SeedPair) (hu : ∀ i, normSq (p i) = 1) (a b : SeedPair → SeedPair)
    (wa : writes g p k a flipA) (wb : writes g p k b flipB)
    (read : (ℕ → P) → HistoryBits) :
    ¬ ∀ i, read (record g (p i)) = i ∧ read (record g (g^[m] (p i))) = i := by
  intro stable
  obtain ⟨e,he,axis⟩ := axis_sign adm
  have hs : (e^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, he, one_pow]
  have hc : ((phaseStep w)^k).re^2 + ((phaseStep w)^k).im^2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, phase_unit, one_pow]
  have pres (u : SeedPair) (j : ℕ) := (iter_read adm axis j u).2.2
  obtain ⟨i,j,ne,h⟩ := paired hs hc away (fun i => unit_ray (hu i))
    (mapLag wa hu (iter_direction adm axis k) pres)
    (mapLag wb hu (iter_direction adm axis k) pres)
  apply ne
  rcases h with h | h
  · exact (stable i).1.symm.trans ((congrArg read (record_eq adm h)).trans (stable j).1)
  · have eq : direction (p i) = direction (g^[m] (p j)) := h.trans (opposite (p j)).symm
    exact (stable i).1.symm.trans ((congrArg read (record_eq adm eq)).trans (stable j).2)

/-- R90. Gdy k realizuje ćwierćobrót, dwa zapisy wykluczają wspólny odczyt
historii rozpoczynanych w 0 i w 2k. Okres tarczy nie jest zadany. -/
theorem memory_limit {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (k : ℕ) (angle : (phaseStep w)^k = Complex.I)
    (p : HistoryBits → SeedPair) (hu : ∀ i, normSq (p i) = 1) (a b : SeedPair → SeedPair)
    (wa : writes g p k a flipA) (wb : writes g p k b flipB)
    (read : (ℕ → P) → HistoryBits) :
    ¬ ∀ i, read (record g (p i)) = i ∧ read (record g (g^[k+k] (p i))) = i := by
  have op : (phaseStep w)^(k+k) = -1 := by rw [pow_add, angle, ← sq, Complex.I_sq]
  exact nonreal_limit adm (by rw [angle, Complex.I_im]; exact one_ne_zero)
    (half_of_even adm ⟨k,rfl⟩ op) p hu a b wa wb read

/-! ### R96 i R90. Konieczność połowy okresu 60 -/

/-- R96. Dowolny mnożnik rzędu 60 daje w chwili 30 półobrót dla obu gałęzi osi. -/
theorem halfway {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (period : orderOf (phaseStep w) = 60) (v : SeedPair) :
    direction (g^[30] v) = half (direction v) := by
  have sqr : ((phaseStep w)^30)^2 = 1 := by
    rw [← pow_mul, show 30 * 2 = 60 by decide, ← period]
    exact pow_orderOf_eq_one _
  have minus : (phaseStep w)^30 = -1 := by
    refine (sq_eq_one_iff.mp sqr).resolve_left ?_
    intro h
    have d := orderOf_dvd_iff_pow_eq_one.mpr h
    rw [period] at d
    omega
  exact half_of_even adm ⟨15,rfl⟩ minus v

/-- R96. Rzeczywista potęga fazy jednostkowej ma kwadrat 1, więc w otwartym
przedziale od 0 do 60 jedyną taką potęgą jest trzydziesta. -/
theorem off_axis {w : ℝ} (period : orderOf (phaseStep w) = 60) {k : ℕ}
    (a : 0 < k) (b : k < 60) (h : k ≠ 30) : (phaseStep w ^ k).im ≠ 0 := by
  intro him
  have sqr := Complex.mul_conj' (phaseStep w ^ k)
  rw [Complex.conj_eq_iff_im.mpr him, ← sq, ← pow_mul, phase_unit,
    Complex.ofReal_one, one_pow] at sqr
  have d := orderOf_dvd_iff_pow_eq_one.mpr sqr
  rw [period] at d
  omega

/-- R96, R90. Konieczność drugiej chwili zapisu dla każdego generatora rzędu 60.
Jeden czytnik historii rozpoznaje słowo bez informacji, czy zaczął w 0, czy w 30.
Dla każdego bitu to samo polecenie działa w 0 i w k. Nie zakładamy kodu R91. -/
theorem opposite_every_order {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (period : orderOf (phaseStep w) = 60) (p : HistoryBits → SeedPair)
    (hu : ∀ i, normSq (p i) = 1) (a b : SeedPair → SeedPair) (read : (ℕ → P) → HistoryBits)
    (stable : ∀ i, read (record g (p i)) = i ∧ read (record g (g^[30] (p i))) = i)
    (k : ℕ) (lo : 0 < k) (hi : k < 60)
    (wa : writes g p k a flipA) (wb : writes g p k b flipB) : k = 30 := by
  by_contra h
  exact nonreal_limit adm (off_axis period lo hi h) (halfway adm period)
    p hu a b wa wb read stable

/-- R90, R96. Wniosek dla czytnika pojedynczego kierunku bez zegara.
Wystarczy odczytać pierwszy wyraz historii. -/
theorem opposite_of_direction {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (period : orderOf (phaseStep w) = 60) (p : HistoryBits → SeedPair)
    (hu : ∀ i, normSq (p i) = 1) (a b : SeedPair → SeedPair) (read : P → HistoryBits)
    (stable : ∀ i, read (direction (p i)) = i ∧ read (direction (g^[30] (p i))) = i)
    (k : ℕ) (lo : 0 < k) (hi : k < 60)
    (wa : writes g p k a flipA) (wb : writes g p k b flipB) : k = 30 :=
  opposite_every_order adm period p hu a b (fun h => read (h 0)) stable k lo hi wa wb

/-- R90. Specjalizacja konieczności do kroku bazowego π/60. -/
theorem only_opposite {g : SeedPair → SeedPair} (adm : Admissible g (Real.pi / 60))
    (p : HistoryBits → SeedPair) (hu : ∀ i, normSq (p i) = 1)
    (a b : SeedPair → SeedPair) (read : (ℕ → P) → HistoryBits)
    (stable : ∀ i, read (record g (p i)) = i ∧ read (record g (g^[30] (p i))) = i)
    (k : ℕ) (lo : 0 < k) (hi : k < 60)
    (wa : writes g p k a flipA) (wb : writes g p k b flipB) : k = 30 := by
  have per : orderOf (phaseStep (Real.pi / 60)) = 60 := by
    simpa using sampled_order (n := 60) (by decide)
  exact opposite_every_order adm per p hu a b read stable k lo hi wa wb

/-- R90. W cyklu bazowym wspólny zapis w 0 i 15 wyklucza wspólny czytnik
historii dla startów w 0 i 30. -/
theorem memory60 {g : SeedPair → SeedPair} (adm : Admissible g (Real.pi / 60))
    (p : HistoryBits → SeedPair) (hu : ∀ i, normSq (p i) = 1) (a b : SeedPair → SeedPair)
    (wa : writes g p 15 a flipA) (wb : writes g p 15 b flipB)
    (read : (ℕ → P) → HistoryBits) :
    ¬ ∀ i, read (record g (p i)) = i ∧ read (record g (g^[30] (p i))) = i := by
  intro stable
  have h := only_opposite adm p hu a b read stable 15 (by decide) (by decide) wa wb
  exact (by decide : (15 : ℕ) ≠ 30) h

end SeedCore.L2_HistoryCoding240.Switch

end

noncomputable section

namespace SeedCore.L2_HistoryCoding240.Code

open Real SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60 SeedCore.L1_GeometricExtremaToClock SeedCore.L2_Memory240

/-! ### R91 i R95. Początek fazy i dwa kroki zegara

Jedna historia przenosi jedno z czterech słów. Jej 60 kolejnych kierunków pozwala
odczytać to samo słowo oraz numer chwili. Zbiór 240 kierunków obejmuje wszystkie
cztery możliwe historie w ustalonej orientacji.
-/

/-- R91. Referencja ustala początek fazy C i nachylenie. Dopuszczamy oba znaki X. -/
structure Reference where
  u : SeedPair
  norm_one : normSq u = 1
  tilt : 3 * blochX u ^ 2 = 1
  im_zero : (blochC u).im = 0
  re_pos : 0 < (blochC u).re

/-- R91. Kąt bazowego kroku F na parach zespolonych. -/
def target : ℝ := π / 60

/-- R91. Pełny takt w wybranej kolejności. -/
def evolve : SeedPair → SeedPair := F target

/-- R91. Mnożnik półkroku na tarczy C ma argument π/60. -/
def zeta : ℂ := rot target

/-- R91. Postać wykładnicza obrotu z L0. -/
theorem rot_as_exp (a : ℝ) : rot a = Complex.exp (a * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold rot
  ring

/-- R91. Kąt tarczy jest dwa razy większy od kąta kwadratury. -/
theorem dial_angle (a : ℝ) : phaseStep a = rot (2 * a) := by
  rw [phaseStep, rot_as_exp, rot_as_exp, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- R91. Półkrok tarczy realizuje Q o kącie π/120. -/
theorem half_step : phaseStep (π / 120) = zeta := by
  rw [dial_angle, show 2 * (π / 120) = target by unfold target; ring]
  rfl

/-- R91. Półkrok rozróżnia dokładnie 120 faz. -/
theorem fine_order : orderOf zeta = 120 := by
  rw [← half_step]
  simpa only [Nat.cast_ofNat] using sampled_order (n := 120) (by decide)

/-- R91. Mnożnik C w standardowym cyklu ma dokładny rząd 60. -/
theorem target_order : orderOf (phaseStep target) = 60 := by
  simpa only [target, Nat.cast_ofNat] using sampled_order (n := 60) (by decide)

/-- R91. Mnożnik tarczy ma moduł jeden przy każdym kącie. -/
theorem unit_rot (w : ℝ) : ‖phaseStep w‖ = 1 := by
  rw [dial_angle, rot_as_exp, Complex.norm_exp_ofReal_mul_I]

/-- R95. Obrót o przeciwny argument ustawia C na dodatniej półosi, o ile C ≠ 0. -/
theorem reference_angle (z : ℂ) : phaseStep (-z.arg / 2) * z = ↑‖z‖ := by
  rw [dial_angle, show 2 * (-z.arg / 2) = -z.arg by ring, rot_as_exp]
  have e : Complex.exp (↑(-z.arg) * Complex.I) * Complex.exp (↑z.arg * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    _ = Complex.exp (↑(-z.arg) * Complex.I) *
        (↑‖z‖ * Complex.exp (↑z.arg * Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = ↑‖z‖ := by rw [mul_left_comm, e, mul_one]

/-- R95. Oba maksima wybierają gałąź F i nachylenie. Wyzerowanie argumentu
nie zmienia X. Nie zakładamy tu rzędu 60. -/
theorem from_maxima {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q) :
    ReadsF g w ∧ ∃ r : Reference, r.u = Q (-(blochC u).arg / 2) u ∧
      blochX r.u = blochX u ∧ blochC r.u = ↑‖blochC u‖ := by
  obtain ⟨sel, hx, _⟩ := return_forced adm u hu p q mx
  have hc : blochC u ≠ 0 := (live_dial_hypotheses adm u hu p q mx).2.1
  let v := Q (-(blochC u).arg / 2) u
  have vx : blochX v = blochX u := Q_fixes_blochX _ _
  have vc : blochC v = ↑‖blochC u‖ :=
    (Q_advances_blochC _ _).trans (reference_angle (blochC u))
  refine ⟨sel, ⟨v, (Q_preserves_normSq _ _).trans hu, by rwa [vx], ?_, ?_⟩, rfl, vx, vc⟩
  · rw [vc, Complex.ofReal_im]
  · rw [vc, Complex.ofReal_re]
    exact norm_pos_iff.mpr hc

/-- R91. Świadek z L1 dostarcza referencji bez dodatkowej hipotezy istnienia. -/
theorem reference_exists : Nonempty Reference := by
  obtain ⟨u, hu, _, mx, _⟩ := precise_witness
  obtain ⟨r, _⟩ := (from_maxima (admissible_F _) u hu 20 15 mx).2
  exact ⟨r⟩

/-- R91. Oś i tarcza są niezerowe, więc każdą można skracać w równościach. -/
theorem live (r : Reference) : blochX r.u ≠ 0 ∧ blochC r.u ≠ 0 := by
  constructor
  · intro h
    have e := r.tilt
    rw [h] at e
    norm_num at e
  · intro h
    exact r.re_pos.ne' (by rw [h, Complex.zero_re])

/-- R92. Sprzężenie ustala fazę początkową referencji. -/
theorem real_dial (r : Reference) : star (blochC r.u) = blochC r.u :=
  Complex.conj_eq_iff_im.mpr r.im_zero

/-! ### R91 i R92. Cztery przygotowania i dwa stałe impulsy -/

/-- R91. Pierwszy bit określa znak względem referencji. -/
def startX (r : Reference) (b : HistoryBits) : ℝ :=
  (if b.1 then -1 else 1) * blochX r.u

/-- R91. Drugi bit wybiera pierwszą lub drugą fazę w parze. -/
def startC (r : Reference) (b : HistoryBits) : ℂ :=
  (if b.2 then zeta else 1) * blochC r.u

/-- R91. Warunki dotyczą wyłącznie startu. Nie wybierają wspólnej fazy amplitud. -/
def spec (r : Reference) (b : HistoryBits) (u : SeedPair) : Prop :=
  normSq u = 1 ∧ blochX u = startX r b ∧ blochC u = startC r b

/-- R92. Stały impuls pierwszego bitu. -/
def first : SeedPair → SeedPair := J

/-- R92. Sprzężenie obu amplitud, po nim półkrok na tarczy. -/
def second (u : SeedPair) : SeedPair := Q (π / 120) (star u.1, star u.2)

/-- R92. Pierwszy impuls zachowuje normy i interwał dowolnej pary stanów. -/
theorem first_isometry : PreservesPair first := by
  refine ⟨J_preserves_normSq, fun u v => ?_⟩
  simpa only [first, F, Q_zero] using F_interval 0 u v

/-- R92. Drugi impuls także zachowuje normy i interwał dowolnej pary stanów. -/
theorem second_isometry : PreservesPair second := by
  constructor
  · intro u
    rw [second, Q_preserves_normSq]
    simp [normSq]
  · intro u v
    rw [second, second, scalarInterval, Q_preserves_wedge]
    have h : canonicalWedge (star u.1, star u.2) (star v.1, star v.2) =
        star (canonicalWedge u v) := by
      simp only [canonicalWedge, star_sub, star_mul]
      ring
    rw [h, norm_star]
    rfl

/-- R92. Odbicie tarczy działa przez C ↦ ζ conj(C) i zachowuje X. -/
theorem second_action (u : SeedPair) :
    blochX (second u) = blochX u ∧ blochC (second u) = zeta * star (blochC u) := by
  constructor
  · rw [second, Q_fixes_blochX]
    simp [blochX, Complex.mul_re]
  · rw [second, Q_advances_blochC, ← half_step, phaseStep]
    simp only [blochC, star_add, star_sub, star_mul, star_star]
    ring

/-- R92. Obie zamiany są odwracalne już na amplitudach. -/
theorem pulse_involutions : Function.Involutive first ∧ Function.Involutive second := by
  refine ⟨J_twice, fun u => ?_⟩
  have h (a : ℝ) (v : SeedPair) :
      (star (Q a v).1, star (Q a v).2) = Q (-a) (star v.1, star v.2) := by
    apply Prod.ext <;>
      simp only [Q, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] <;> ring
  unfold second
  rw [h, star_star, star_star, Q_add, add_neg_cancel, Q_zero]

/-- R91. Sama referencja reprezentuje słowo (false, false). -/
theorem start_spec (r : Reference) : spec r (false, false) r.u := by
  simp [spec, startX, startC, r.norm_one]

/-- R92. Działanie J zmienia wyłącznie pierwszy bit startu. -/
theorem first_write (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) :
    spec r (flipA b) (first u) := by
  refine ⟨(first_isometry.1 u).trans hu.1, ?_, (J_fixes_blochC u).trans hu.2.2⟩
  rw [first, J_negates_blochX, hu.2.1]
  cases h : b.1 <;> simp [startX, flipA, h]

/-- R92. Na początku fazy odbicie z półkrokiem dokładnie wymienia wartości bitu B. -/
theorem second_write (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) :
    spec r (flipB b) (second u) := by
  refine ⟨(second_isometry.1 u).trans hu.1, (second_action u).1.trans hu.2.1, ?_⟩
  have hz : zeta * star zeta = 1 := by
    rw [Complex.star_def, Complex.mul_conj', ← half_step, unit_rot]
    norm_num
  rw [(second_action u).2, hu.2.2]
  cases h : b.2 <;> simp [startC, flipB, h, real_dial]
  rw [Complex.star_def] at hz
  rw [← mul_assoc, hz, one_mul]

/-- R91. Cztery starty otrzymujemy z tej samej referencji przez jawne impulsy. -/
theorem starts (r : Reference) (b : HistoryBits) : ∃ u : SeedPair, spec r b u := by
  have h := start_spec r
  have a := first_write r _ _ h
  rcases b with ⟨_ | _, _ | _⟩
  · exact ⟨_, h⟩
  · exact ⟨_, second_write r _ _ h⟩
  · exact ⟨_, a⟩
  · exact ⟨_, second_write r _ _ a⟩

/-- R91. Wszystkie cztery starty mają kwadrat współrzędnej osiowej równy 1/3. -/
theorem start_tilt (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) :
    3 * blochX u ^ 2 = 1 := by
  rw [hu.2.1]
  cases h : b.1 <;> simp [startX, h, r.tilt]

/-- R91. Każdy z czterech startów zachowuje oba maksima przy odstępach 20 i 15. -/
theorem preserve_shapes (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) :
    bestReadings evolve u 20 15 := by
  have h := best_iff 60 20 15 (by decide) (by decide) (by decide) _
    (admissible_F _) u hu.1
  norm_num only [Nat.cast_ofNat] at h
  exact h.mpr ⟨fun _ => rfl, start_tilt r b u hu, 5, by decide, rfl, rfl, rfl⟩

/-! ### R91. Kierunki, okres i dekoder -/

/-- R91. Współrzędne kierunku w kolejności SEED. -/
def point (x : ℝ) (c : ℂ) : ℝ × ℝ × ℝ := (x, c.im, c.re)

/-- R91. Przejście do trzech współrzędnych jest różnowartościowe. -/
theorem point_eq_iff {x y : ℝ} {c d : ℂ} :
    point x c = point y d ↔ x = y ∧ c = d := by
  constructor
  · intro h
    obtain ⟨hx, hcd⟩ := Prod.mk.inj h
    exact ⟨hx, Complex.ext (Prod.mk.inj hcd).2 (Prod.mk.inj hcd).1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- R91. Z kierunku odtwarzamy X i pełne zespolone C. -/
theorem ray_components {u v : SeedPair} (e : direction u = direction v) :
    blochX u = blochX v ∧ blochC u = blochC v :=
  point_eq_iff.mp e

/-- R95. Stały mnożnik osi podnosi się do potęgi o wykładniku równym liczbie taktów. -/
theorem iterate_axis {g : SeedPair → SeedPair} {a : ℝ}
    (h : ∀ u, blochX (g u) = a * blochX u) (u : SeedPair) (j : ℕ) :
    blochX (g^[j] u) = a ^ j * blochX u := by
  induction j with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', h, ih, pow_succ', mul_assoc]

/-- R95. Gałąź F zmienia znak X przy każdym kroku. -/
theorem iterate_axis_F {g : SeedPair → SeedPair} {w : ℝ} (sel : ReadsF g w)
    (u : SeedPair) (j : ℕ) : blochX (g^[j] u) = (-1) ^ j * blochX u := by
  apply iterate_axis
  intro v
  rw [neg_one_mul]
  exact (congrArg Prod.fst (sel v)).trans (F_negates_blochX w v)

/-- R95. Prawo ewolucji C jest wspólne dla obu dopuszczalnych gałęzi. -/
theorem iterate_dial {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (j : ℕ) : blochC (g^[j] u) = phaseStep w ^ j * blochC u := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', adm.2, ih, pow_succ' (phaseStep w) k, mul_assoc, phaseStep]

/-- R91. Pozycja słowa b po j taktach. Chwilę numerujemy względem ustalonego początku. -/
def position (r : Reference) (b : HistoryBits) (j : ℕ) : ℝ × ℝ × ℝ :=
  point ((-1) ^ j * startX r b) (phaseStep target ^ j * startC r b)

/-- R91. W jednej chwili leżą dwie sąsiednie fazy o numerach 2j i 2j+1. -/
theorem position_formula (r : Reference) (b : HistoryBits) (j : ℕ) :
    position r b j = point ((-1) ^ j * (if b.1 then -1 else 1) * blochX r.u)
      (zeta ^ (2 * j + b.2.toNat) * blochC r.u) := by
  have hb : (if b.2 then zeta else 1) = zeta ^ b.2.toNat := by cases b.2 <;> simp
  rw [position, startX, startC, hb, pow_add, pow_mul, mul_assoc, mul_assoc]
  rfl

/-- R91. Wzór ruchu wynika z warunków startowych i działania F. -/
theorem at_tick (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) (j : ℕ) :
    direction (evolve^[j] u) = position r b j := by
  change point (blochX _) (blochC _) = _
  rw [evolve, iterate_axis_F (g := F target) (w := target) (fun _ => rfl),
    iterate_F_blochC, hu.2.1, hu.2.2]
  rfl

/-- R91. Po pełnym obiegu wraca kierunek. -/
theorem after_lap (r : Reference) (b : HistoryBits) (j : ℕ) :
    position r b (j + 60) = position r b j := by
  have e : phaseStep target ^ 60 = 1 := (IsPrimitiveRoot.iff_orderOf.mpr target_order).pow_eq_one
  simp only [position, pow_add, e, show (-1 : ℝ) ^ 60 = 1 by norm_num, mul_one]

/-- R91. Pozycja zależy od reszty numeru taktu modulo 60. -/
theorem reduce_tick (r : Reference) (b : HistoryBits) (j : ℕ) :
    position r b (j % 60) = position r b j := by
  have e (k : ℕ) : position r b (j % 60 + 60 * k) = position r b (j % 60) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, after_lap, ih]
  exact ((congrArg (position r b) (Nat.mod_add_div j 60)).symm.trans (e (j / 60))).symm

/-- R91. Etykieta zawiera jedno z czterech słów i jedną z 60 chwil. -/
def encode (r : Reference) (p : Place240) : ℝ × ℝ × ℝ := position r p.1 p.2.val

/-- R91. Równość faz ustala czas i drugi bit, a niezerowa oś ustala pierwszy bit. -/
theorem labels_distinct (r : Reference) : Function.Injective (encode r) := by
  rintro ⟨⟨a, t⟩, j⟩ ⟨⟨a', t'⟩, k⟩ e
  simp only [encode, position_formula, point_eq_iff] at e
  obtain ⟨hx, hc⟩ := live r
  have ht := Bool.toNat_le t
  have ht' := Bool.toNat_le t'
  have eq : 2 * j.val + t.toNat = 2 * k.val + t'.toNat :=
    (IsPrimitiveRoot.iff_orderOf.mpr fine_order).pow_inj (by omega) (by omega)
      (mul_right_cancel₀ hc e.2)
  have ej : j = k := Fin.ext (by omega)
  have et : t = t' := by
    have e' : t.toNat = t'.toNat := by omega
    cases t <;> cases t' <;> first | rfl | contradiction
  subst k
  subst t'
  have hn : (-1 : ℝ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha := mul_left_cancel₀ hn (mul_right_cancel₀ hx e.1)
  have : a = a' := by cases a <;> cases a' <;> first | rfl | norm_num at ha
  rw [this]

/-- R91. Liczymy różne kierunki czterech historii, każdej w 60 chwilach. -/
theorem code_size (r : Reference) : (Set.range (encode r)).ncard = 240 := by
  rw [Set.ncard_range_of_injective (labels_distinct r), Nat.card_eq_fintype_card, card_place240]

/-- R91. Odwrotność ma gwarancję poprawności na obrazie kodu. -/
def readAt (r : Reference) : (ℝ × ℝ × ℝ) → Place240 := Function.invFun (encode r)

/-- R91. Lewa odwrotność odtwarza każdą z 240 etykiet. -/
theorem read_encode (r : Reference) (p : Place240) : readAt r (encode r p) = p :=
  Function.leftInverse_invFun (labels_distinct r) p

/-- R91. Dekoder położenia działa dla dowolnej liczby pełnych obiegów. -/
theorem read_position (r : Reference) (b : HistoryBits) (j : ℕ) :
    readAt r (position r b j) = (b, ⟨j % 60, by omega⟩) := by
  rw [← reduce_tick r b j]
  exact read_encode r (b, ⟨j % 60, by omega⟩)

/-- R91. Jeden kierunek wystarcza do odczytu obu bitów i czasu modulo 60. -/
theorem decode (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) (j : ℕ) :
    readAt r (direction (evolve^[j] u)) = (b, ⟨j % 60, by omega⟩) := by
  rw [at_tick r b u hu, read_position]

/-- R92. Po obiegu stan spełnia te same warunki startowe co na początku. -/
theorem ready (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) :
    spec r b (evolve^[60] u) := by
  have hn (j : ℕ) : normSq (evolve^[j] u) = 1 := by
    induction j with
    | zero => exact hu.1
    | succ k ih => rw [Function.iterate_succ_apply', evolve, F_preserves_normSq]; exact ih
  have h : direction (evolve^[60] u) = direction u :=
    (at_tick r b u hu 60).trans ((after_lap r b 0).trans (at_tick r b u hu 0).symm)
  obtain ⟨hx, hc⟩ := ray_components h
  exact ⟨hn _, hx.trans hu.2.1, hc.trans hu.2.2⟩

/-- R92. Zmiany obu bitów przed startem dają ten sam odczyt w obu kolejnościach.
Porównanie dotyczy wyników dekodowania. -/
theorem both_orders (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) (j : ℕ) :
    let read := fun v => readAt r (direction (evolve^[j] v))
    let i : Fin 60 := ⟨j % 60, by omega⟩
    read (first u) = (flipA b, i) ∧ read (second u) = (flipB b, i) ∧
    read (first (second u)) = (flipA (flipB b), i) ∧
    read (second (first u)) = (flipB (flipA b), i) ∧
    read (first (second u)) = read (second (first u)) := by
  have a := first_write r b u hu
  have c := second_write r b u hu
  have ac := decode r _ _ (first_write r _ _ c) j
  have ca := decode r _ _ (second_write r _ _ a) j
  exact ⟨decode r _ _ a j, decode r _ _ c j, ac, ca, ac.trans ca.symm⟩

/-! ### R92. Stałe polecenia w każdej kolejności cyklu -/

/-- R92. Obie dopuszczalne gałęzie mają wspólny dla wszystkich stanów znak kroku osi. -/
theorem axis_factor {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) :
    ∃ a : ℝ, a ^ 2 = 1 ∧ ∀ u j, blochX (g^[j] u) = a ^ j * blochX u := by
  rcases two_branches adm.1 adm.2 with sel | sel
  · refine ⟨1, one_pow _, iterate_axis ?_⟩
    intro u
    rw [one_mul]
    exact (congrArg Prod.fst (sel u)).trans (Q_fixes_blochX w u)
  · exact ⟨-1, by norm_num, iterate_axis_F sel⟩

/-- R92. Pierwsze polecenie działa o każdej porze, także w gałęzi zachowującej X. -/
theorem first_transport {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u)
    (v : SeedPair) (hv : spec r (flipA b) v) (j : ℕ) :
    direction (first (g^[j] u)) = direction (g^[j] v) := by
  obtain ⟨a, _, ax⟩ := axis_factor adm
  have ha := first_write r b u hu
  apply point_eq_iff.mpr
  rw [first, J_negates_blochX, J_fixes_blochC, ax, ax, iterate_dial adm,
    iterate_dial adm, hv.2.1, hv.2.2, ← ha.2.1, ← ha.2.2, first,
    J_negates_blochX, J_fixes_blochC, mul_neg]
  exact ⟨rfl, rfl⟩

/-- R92. Przeciwne indeksy mają tę samą parzystość i sprzężone mnożniki fazowe. -/
theorem reverse_factors {w : ℝ} (period : orderOf (phaseStep w) = 60)
    {a : ℝ} (ha : a ^ 2 = 1) {j k : ℕ} (h : 60 ∣ j + k) :
    a ^ j = a ^ k ∧ star (phaseStep w ^ j) = phaseStep w ^ k := by
  constructor
  · have half : 2 ∣ j + k := dvd_trans (by decide : 2 ∣ 60) h
    have e : a ^ j * a ^ k = 1 := by
      rw [← pow_add]
      obtain ⟨m, hm⟩ := half
      rw [hm, pow_mul, ha, one_pow]
    have f : a ^ k * a ^ k = 1 := by
      rw [← sq, ← pow_mul, mul_comm k 2, pow_mul, ha, one_pow]
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one f) (e.trans f.symm)
  · have e : phaseStep w ^ j * phaseStep w ^ k = 1 := by
      rw [← pow_add, ← orderOf_dvd_iff_pow_eq_one, period]
      exact h
    have f : phaseStep w ^ j * star (phaseStep w ^ j) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', norm_pow, unit_rot]
      norm_num
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e) (f.trans e.symm)

/-- R92. Dla dowolnego generatora rzędu 60 drugie polecenie zmienia bit B
i odwraca numer chwili. Wystarcza dopuszczalność, także dla gałęzi Q. -/
theorem second_transport {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (period : orderOf (phaseStep w) = 60)
    (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u)
    (v : SeedPair) (hv : spec r (flipB b) v) (j k : ℕ) (h : 60 ∣ j + k) :
    direction (second (g^[j] u)) = direction (g^[k] v) := by
  obtain ⟨a, ha, ax⟩ := axis_factor adm
  obtain ⟨eqx, eqc⟩ := reverse_factors period ha h
  have hb := second_write r b u hu
  apply point_eq_iff.mpr
  constructor
  · rw [(second_action _).1, ax, ax, eqx, hv.2.1, ← hb.2.1, (second_action u).1]
  · rw [(second_action _).2, iterate_dial adm, iterate_dial adm, star_mul, eqc,
      hv.2.2, ← hb.2.2, (second_action u).2]
    ring

/-- R92. Ta sama para izometrii działa dla czterech przygotowań w chwilach 0 i 30.
Termin wykonania polecenia jest dany z zewnątrz. -/
theorem calibrated_actions {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (period : orderOf (phaseStep w) = 60) (r : Reference) (p : HistoryBits → SeedPair)
    (h : ∀ i, spec r i (p i)) :
    PreservesPair first ∧ PreservesPair second ∧
    ∀ i j, j = 0 ∨ j = 30 →
      direction (first (g^[j] (p i))) = direction (g^[j] (p (flipA i))) ∧
      direction (second (g^[j] (p i))) = direction (g^[j] (p (flipB i))) := by
  refine ⟨first_isometry, second_isometry, fun i j hj => ⟨
    first_transport adm r i _ (h i) _ (h _) j,
    second_transport adm period r i _ (h i) _ (h _) j j ?_⟩⟩
  rcases hj with rfl | rfl <;> decide

/-- R92. Pierwszy impuls zachowuje numer pozycji w standardowym cyklu. -/
theorem flip_first_any (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u)
    (j : ℕ) : direction (first (evolve^[j] u)) = position r (flipA b) j := by
  obtain ⟨v, hv⟩ := starts r (flipA b)
  exact (first_transport (admissible_F target) r b u hu v hv j).trans (at_tick r _ v hv j)

/-- R92. W jednym obiegu odbicie z półkrokiem wysyła j na 60 − j. -/
theorem reversed_tick (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u)
    (j : ℕ) (hj : j ≤ 60) : direction (second (evolve^[j] u)) = position r (flipB b) (60 - j) := by
  obtain ⟨v, hv⟩ := starts r (flipB b)
  exact (second_transport (admissible_F target) target_order r b u hu v hv j (60 - j)
    (by rw [Nat.add_sub_of_le hj])).trans (at_tick r _ v hv _)

/-- R92. Próba wykonania drugiego polecenia w 15 zmienia odczyt czasu na 45. -/
theorem second_at_quarter (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) :
    readAt r (direction (second (evolve^[15] u))) = (flipB b, 45) := by
  rw [reversed_tick r b u hu 15 (by decide), read_position]
  rfl

/-- R92. Dla tego stałego impulsu zachowanie czasu zachodzi dokładnie w 0 i 30
w każdym obiegu. Nie jest to ograniczenie dla dowolnej pary poleceń. -/
theorem second_keeps_time_iff (r : Reference) (b : HistoryBits) (u : SeedPair)
    (hu : spec r b u) (j : ℕ) :
    readAt r (direction (second (evolve^[j] u))) = (flipB b, ⟨j % 60, by omega⟩) ↔
      j % 60 = 0 ∨ j % 60 = 30 := by
  obtain ⟨v, hv⟩ := starts r (flipB b)
  have e : 60 ∣ j + (60 - j % 60) := by omega
  have h := second_transport (admissible_F target) target_order r b u hu v hv j _ e
  change direction (second (evolve^[j] u)) = direction (evolve^[60 - j % 60] v) at h
  rw [h, decode r _ v hv]
  simp only [Prod.mk.injEq, true_and, Fin.mk.injEq]
  omega

/-! ### R95. Jedna kalibracja kolejności dla całego śladu -/

/-- R95. Każdy mnożnik rzędu 60 to potęga standardowego generatora
z wykładnikiem względnie pierwszym z 60. -/
theorem cycle_generator {w : ℝ} (h : orderOf (phaseStep w) = 60) :
    ∃ d : ℕ, d < 60 ∧ d.Coprime 60 ∧ phaseStep target ^ d = phaseStep w :=
  (IsPrimitiveRoot.iff_orderOf.mpr target_order).isPrimitiveRoot_iff.mp
    (IsPrimitiveRoot.iff_orderOf.mpr h)

/-- R95. Każdy generator zachowuje parzystość indeksów. -/
theorem generator_odd {d : ℕ} (h : d.Coprime 60) : Odd d :=
  Nat.coprime_two_right.mp (h.of_dvd_right (by decide : 2 ∣ 60))

/-- R95. Przejście od kolejności generatora d do kolejności wzorcowej. -/
def tickMap (d : ℕ) (t : Fin 60) : Fin 60 := ⟨d * t.val % 60, by omega⟩

/-- R95. Odwrotny mnożnik jest stały dla wszystkich czterech słów i wszystkich taktów. -/
def unmap (d : ℕ) (t : Fin 60) : Fin 60 :=
  ⟨((d : ZMod 60)⁻¹ * t.val).val, ZMod.val_lt _⟩

/-- R95. Odwrócenie mnożnika przywraca czas modulo 60 dla każdego j. -/
theorem unmap_mul {d : ℕ} (hd : d.Coprime 60) (j : ℕ) :
    unmap d ⟨d * j % 60, by omega⟩ = ⟨j % 60, by omega⟩ := by
  apply Fin.ext
  simp only [unmap, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc]
  rw [mul_comm _ (d : ZMod 60), ZMod.coe_mul_inv_eq_one _ hd, one_mul, ZMod.val_natCast]

/-- R95. Kalibracja jest lewą odwrotnością zmiany numeracji. -/
theorem undo_tick {d : ℕ} (hd : d.Coprime 60) : Function.LeftInverse (unmap d) (tickMap d) := by
  intro t
  exact (unmap_mul hd t.val).trans (Fin.ext (Nat.mod_eq_of_lt t.isLt))

/-- R95. Zmiana numeracji nie utożsamia dwóch różnych chwil. -/
theorem remap {d : ℕ} (hd : d.Coprime 60) : Function.Injective (tickMap d) :=
  (undo_tick hd).injective

/-- R95. Kalibracja daje permutację chwil. Jej odwrotność ma podany jawny wzór. -/
theorem tick_permutation {d : ℕ} (hd : d.Coprime 60) :
    Function.Bijective (tickMap d) ∧ Function.RightInverse (unmap d) (tickMap d) := by
  have b := Finite.injective_iff_bijective.mp (remap hd)
  exact ⟨b, (undo_tick hd).rightInverse_of_surjective b.2⟩

/-- R95. W gałęzi F nieparzystość d zachowuje kolejność zmian znaku.
Zgodność dotyczy kierunków po przeliczeniu czasu j ↦ d·j. -/
theorem arbitrary_tick {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {d : ℕ} (hd : d.Coprime 60) (step : phaseStep target ^ d = phaseStep w)
    (u : SeedPair) (j : ℕ) : direction (g^[j] u) = direction (evolve^[d * j] u) := by
  apply point_eq_iff.mpr
  rw [evolve, iterate_axis_F sel, iterate_axis_F (g := F target) (w := target) (fun _ => rfl),
    iterate_dial adm, iterate_F_blochC, pow_mul, pow_mul, (generator_odd hd).neg_one_pow, step]
  exact ⟨rfl, rfl⟩

/-- R95. Tylko indeks czasu podlega korekcie. Poprawność zakłada znajomość generatora. -/
def calibrated (r : Reference) (d : ℕ) (x : ℝ × ℝ × ℝ) : Place240 :=
  ((readAt r x).1, unmap d (readAt r x).2)

/-- R95. Współrzędne w chwili d·j dają po kalibracji numer j modulo 60. -/
theorem calibrated_position {d : ℕ} (hd : d.Coprime 60) (r : Reference)
    (b : HistoryBits) (j : ℕ) :
    calibrated r d (position r b (d * j)) = (b, ⟨j % 60, by omega⟩) := by
  rw [calibrated, read_position]
  exact congrArg (Prod.mk b) (unmap_mul hd j)

/-- R95. Jeden wybór d odwraca numerację w całym śladzie. -/
theorem calibrated_read {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {d : ℕ} (hd : d.Coprime 60) (step : phaseStep target ^ d = phaseStep w)
    (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) (j : ℕ) :
    calibrated r d (direction (g^[j] u)) = (b, ⟨j % 60, by omega⟩) := by
  rw [arbitrary_tick adm sel hd step, at_tick r b u hu, calibrated_position hd]

/-- R95. Pierwsze polecenie zmienia bit A bez zmiany odczytanej chwili. -/
theorem calibrated_first {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {d : ℕ} (hd : d.Coprime 60) (step : phaseStep target ^ d = phaseStep w)
    (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) (j : ℕ) :
    calibrated r d (direction (first (g^[j] u))) = (flipA b, ⟨j % 60, by omega⟩) := by
  obtain ⟨v, hv⟩ := starts r (flipA b)
  rw [first_transport adm r b u hu v hv, calibrated_read adm sel hd step r _ v hv]

/-- R92 i R95. Próbę w ćwierci okresu kalibracja odczyta jako 45
również przy zmianie zwrotu lub wyborze innego generatora. -/
theorem calibrated_quarter {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {d : ℕ} (hd : d.Coprime 60) (step : phaseStep target ^ d = phaseStep w)
    (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) :
    calibrated r d (direction (second (g^[15] u))) = (flipB b, 45) := by
  have per : orderOf (phaseStep w) = 60 := by
    rw [← step]
    exact ((IsPrimitiveRoot.iff_orderOf.mpr target_order).pow_of_coprime d hd).eq_orderOf.symm
  obtain ⟨v, hv⟩ := starts r (flipB b)
  rw [second_transport adm per r b u hu v hv 15 45 (by decide),
    calibrated_read adm sel hd step r _ v hv]
  rfl

/-! ### R95. Przeniesienie obu maksimów bez ograniczeń na argument C -/

/-- R95. Uniwersalny ślad przed uwzględnieniem współrzędnych stanu początkowego. -/
def basisTick (w : ℝ) (j : ℕ) : ℝ × ℝ × ℝ := point ((-1) ^ j) (phaseStep w ^ j)

/-- R95. Skalowanie osi przez X i mnożenie zespolone przez C w kolejności (Im, Re). -/
def frameMap (u : SeedPair) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * blochX u, p.2.1 * (blochC u).re + p.2.2 * (blochC u).im,
    p.2.2 * (blochC u).re - p.2.1 * (blochC u).im)

/-- R95. Czynnik zmiany wyznacznika przy wyborze stanu u. -/
def frameWeight (u : SeedPair) : ℝ := blochX u * ‖blochC u‖ ^ 2

/-- R95. Każdy ślad gałęzi F jest obrazem tego samego wzorca dla ustalonego w. -/
theorem tick_in_frame {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) (u : SeedPair) (j : ℕ) :
    direction (g^[j] u) = frameMap u (basisTick w j) := by
  simp only [direction, iterate_axis_F sel, iterate_dial adm, frameMap, basisTick, point,
    Complex.mul_im, Complex.mul_re]
  rw [add_comm]

/-- R95. Jeden czynnik skaluje wszystkie zorientowane wyznaczniki trójek. -/
theorem frame_det (u : SeedPair) (a b c : ℝ × ℝ × ℝ) :
    det3 (frameMap u a) (frameMap u b) (frameMap u c) = frameWeight u * det3 a b c := by
  simp only [det3, frameMap, frameWeight, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- R95. Mapa współrzędnych przenosi różnice kierunków. -/
theorem frame_sub (u : SeedPair) (a b : ℝ × ℝ × ℝ) :
    frameMap u a - frameMap u b = frameMap u (a - b) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [frameMap, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- R95. Ten sam czynnik skaluje wyznacznik różnic czterech kierunków. -/
theorem frame_volume (u : SeedPair) (a b c d : ℝ × ℝ × ℝ) :
    volume (frameMap u a) (frameMap u b) (frameMap u c) (frameMap u d) =
      frameWeight u * volume a b c d := by
  have e (x y z t : ℝ × ℝ × ℝ) : volume x y z t = det3 (y - x) (z - x) (t - x) := rfl
  rw [e, frame_sub, frame_sub, frame_sub, frame_det, e]

/-- R95. Przy dowolnych odstępach p i q oba wyniki zależą od startu tylko przez X·|C|². -/
theorem shape_factors {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) (u : SeedPair) (p q : ℕ) :
    4 * (readTriple (g^[p]) u).im = frameWeight u *
      det3 (basisTick w 0) (basisTick w p) (basisTick w (p + p)) ∧
    test (g^[q]) u = frameWeight u *
      volume (basisTick w 0) (basisTick w q) (basisTick w (q + q)) (basisTick w (q + (q + q))) := by
  have h := tick_in_frame adm sel u
  have h0 : direction u = frameMap u (basisTick w 0) := h 0
  constructor
  · rw [readTriple, triple_volume, ← Function.iterate_add_apply, h0, h, h, frame_det]
  · simp only [test, ← Function.iterate_add_apply, h0, h, frame_volume]

/-- R95. Zmiana znaku osi i zmiana początku fazy nie wpływają na kwadrat czynnika. -/
theorem frame_weight_sq (u : SeedPair) (hu : normSq u = 1) (hx : 3 * blochX u ^ 2 = 1) :
    frameWeight u ^ 2 = 4 / 27 := by
  have h := bloch_radius_identity u
  rw [hu] at h
  have ax : blochX u ^ 2 = 1 / 3 := by linarith
  have ct : ‖blochC u‖ ^ 2 = 2 / 3 := by linarith
  rw [frameWeight, mul_pow, ax, ct]
  norm_num

/-- R95. Dla tej samej mapy i tych samych opóźnień przenosimy oba globalne
maksima na każdy jednostkowy stan o 3X² = 1. Nie wymaga to okresu 60. -/
theorem transfer_shapes {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q)
    (v : SeedPair) (hv : normSq v = 1) (hx : 3 * blochX v ^ 2 = 1) :
    bestReadings g v p q := by
  obtain ⟨sel, xu, _⟩ := return_forced adm u hu p q mx
  obtain ⟨tu, vu⟩ := shape_factors adm sel u p q
  obtain ⟨tv, vv⟩ := shape_factors adm sel v p q
  have hw := (frame_weight_sq u hu xu).trans (frame_weight_sq v hv hx).symm
  have ht : (4 * (readTriple (g^[p]) u).im) ^ 2 = (4 * (readTriple (g^[p]) v).im) ^ 2 := by
    rw [tu, tv, mul_pow, mul_pow (frameWeight v), hw]
  have htest : test (g^[q]) u ^ 2 = test (g^[q]) v ^ 2 := by
    rw [vu, vv, mul_pow, mul_pow (frameWeight v), hw]
  intro f t ad z hz i j
  obtain ⟨firstBound, secondBound⟩ := mx f t ad z hz i j
  exact ⟨by linarith only [firstBound, ht], secondBound.trans_eq htest⟩

/-! ### R92 i R95. Zmiana drugiego bitu z użyciem pomiaru fazy

Ten dodatkowy regulator wybiera znak kąta na podstawie bieżącego stanu. Nie jest
jednym z dwóch stałych impulsów z twierdzenia o wspólnych chwilach zapisu. -/

/-- R95. Decyzja korzysta ze znaku części rzeczywistej 60. harmonicznej. -/
def controlAngle (u : SeedPair) : ℝ :=
  if (blochC u ^ 60).re < 0 then -(π / 120) else π / 120

/-- R95. Sprzężenie zwrotne z odczytu C wybiera jeden z dwóch półkroków. -/
def feedback (u : SeedPair) : SeedPair := Q (controlAngle u) u

/-- R95. Zachowanie normy jest punktowe. Kąty dla dwóch argumentów mogą być różne. -/
theorem norm_feedback (u : SeedPair) : normSq (feedback u) = normSq u :=
  Q_preserves_normSq _ _

/-- R95. Sześćdziesiąta potęga półkroku jest równa −1. -/
theorem half_power : zeta ^ 60 = -1 := by
  have h := IsPrimitiveRoot.iff_orderOf.mpr fine_order
  have e : (zeta ^ 60) ^ 2 = 1 := by rw [← pow_mul]; exact h.pow_eq_one
  exact (sq_eq_one_iff.mp e).resolve_left (h.pow_ne_one_of_pos_of_lt (by decide) (by decide))

/-- R95. Półkrok o przeciwnym znaku cofa mnożenie przez ζ. -/
theorem opposite_tick : phaseStep (-(π / 120)) * zeta = 1 := by
  rw [← half_step, dial_angle, dial_angle, rot_as_exp, rot_as_exp, ← Complex.exp_add]
  simp

/-- R95. Wkład czasu znika po podniesieniu do potęgi 60, pozostaje znak drugiego bitu. -/
theorem power_at (b : Bool) (j : ℕ) :
    (zeta ^ (2 * j + b.toNat)) ^ 60 = (-1 : ℂ) ^ b.toNat := by
  rw [pow_right_comm, half_power, pow_add, pow_mul]
  norm_num

/-- R95. Potęga C referencji pozostaje rzeczywista i dodatnia. -/
theorem real_power (r : Reference) : ∃ t : ℝ, 0 < t ∧ blochC r.u ^ 60 = ↑t := by
  have e : blochC r.u = ↑(blochC r.u).re :=
    Complex.ext rfl (r.im_zero.trans (Complex.ofReal_im _).symm)
  refine ⟨(blochC r.u).re ^ 60, pow_pos r.re_pos _, ?_⟩
  rw [Complex.ofReal_pow]
  exact congrArg (fun z : ℂ => z ^ 60) e

/-- R95. Zmiana znaku liczby o dodatniej części rzeczywistej odwraca decyzję. -/
theorem power_decision (z : ℂ) (e : 0 < z.re) (b : Bool) :
    (if ((-1 : ℂ) ^ b.toNat * z).re < 0 then -(π / 120) else π / 120) =
      if b then -(π / 120) else π / 120 := by
  cases b
  · rw [Bool.toNat_false, pow_zero, one_mul, ite_eq_right (not_lt.mpr e.le)]
    rfl
  · rw [Bool.toNat_true, pow_one, neg_one_mul, Complex.neg_re, ite_eq_left (neg_lt_zero.mpr e)]
    rfl

/-- R95. Znak harmonicznej rozpoznaje bit B na całym obrazie kodu. -/
theorem harmonic_bit (r : Reference) (b : Bool) (j : ℕ) (u : SeedPair)
    (h : blochC u = zeta ^ (2 * j + b.toNat) * blochC r.u) :
    controlAngle u = if b then -(π / 120) else π / 120 := by
  rw [controlAngle, h, mul_pow, power_at]
  obtain ⟨t, ht, et⟩ := real_power r
  rw [et]
  exact power_decision ↑t ht b

/-- R95. Wybrany półkrok zamienia fazy wewnątrz jednej pary. -/
theorem switch_step (b : Bool) (j : ℕ) :
    phaseStep (if b then -(π / 120) else π / 120) * zeta ^ (2 * j + b.toNat) =
      zeta ^ (2 * j + (!b).toNat) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, Bool.toNat_false, Nat.add_zero, Bool.not_false,
      Bool.toNat_true, half_step, pow_succ']
  · simp only [ite_true, Bool.toNat_true, Bool.not_true, Bool.toNat_false, Nat.add_zero, pow_succ']
    rw [← mul_assoc, opposite_tick, one_mul]

/-- R95. Zmiana B działa na każdym reprezentancie kierunku, również w chwili 15. -/
theorem feedback_position (r : Reference) (b : HistoryBits) (j : ℕ) (u : SeedPair)
    (h : direction u = position r b j) :
    direction (feedback u) = position r (flipB b) j := by
  rw [position_formula] at h ⊢
  obtain ⟨hx, hc⟩ := point_eq_iff.mp h
  apply point_eq_iff.mpr
  rw [feedback, Q_fixes_blochX, Q_advances_blochC, harmonic_bit r _ j u hc, hx, hc]
  rw [← mul_assoc (rot _ ^ 2), ← phaseStep, switch_step]
  exact ⟨rfl, rfl⟩

/-- R95. Regulator przenosi stan w pozycję drugiego słowa przy tym samym czasie. -/
theorem feedback_any (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u)
    (j : ℕ) : direction (feedback (evolve^[j] u)) = position r (flipB b) j :=
  feedback_position r b j _ (at_tick r b u hu j)

/-- R95. Przy wzorcowej numeracji regulator zmienia wyłącznie odczyt bitu B. -/
theorem feedback_decoded (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u)
    (j : ℕ) : readAt r (direction (feedback (evolve^[j] u))) = (flipB b, ⟨j % 60, by omega⟩) := by
  rw [feedback_any r b u hu, read_position]

/-- R95. Ta sama kalibracja odczytuje słowo po zmianie bitu B z pomiarem fazy. -/
theorem calibrated_switch {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {d : ℕ} (hd : d.Coprime 60) (step : phaseStep target ^ d = phaseStep w)
    (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) (j : ℕ) :
    calibrated r d (direction (feedback (g^[j] u))) = (flipB b, ⟨j % 60, by omega⟩) := by
  have e := (arbitrary_tick adm sel hd step u j).trans (at_tick r b u hu (d * j))
  rw [feedback_position r b _ _ e, calibrated_position hd]

/-! ### R92 i R95. Słowo przy nieznanej chwili rozpoczęcia odczytu -/

/-- R95. Surowy odczyt zwraca prawidłowe słowo. Bez kalibracji czas jest
mnożony przez d modulo 60. -/
theorem reordered_read {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {d : ℕ} (hd : d.Coprime 60) (step : phaseStep target ^ d = phaseStep w)
    (r : Reference) (b : HistoryBits) (u : SeedPair) (hu : spec r b u) (j : ℕ) :
    readAt r (direction (g^[j] u)) = (b, ⟨d * j % 60, by omega⟩) := by
  rw [arbitrary_tick adm sel hd step, decode r b u hu]

/-- R92. Czytnik słowa ogląda pierwszy kierunek podanego fragmentu historii. -/
def wordRead (r : Reference) (s : ℕ → ℝ × ℝ × ℝ) : HistoryBits := (readAt r (s 0)).1

/-- R92. Jeden czytnik rozpoznaje słowo ze śladu zaczętego w dowolnej chwili,
w tym 0 i 30, bez podania tej chwili ani numeru generatora. -/
theorem history_read {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) (period : orderOf (phaseStep w) = 60) (r : Reference)
    (b : HistoryBits) (u : SeedPair) (hu : spec r b u) (j : ℕ) :
    wordRead r (record g (g^[j] u)) = b := by
  obtain ⟨d, _, hd, step⟩ := cycle_generator period
  exact congrArg Prod.fst (reordered_read adm sel hd step r b u hu j)

/-- R95. Oba polecenia stosowane przy dowolnej chwili są dobrze określone na kierunkach.
Drugi z poniższych operatorów korzysta z pomiaru fazy. -/
theorem pulse_descends {u v : SeedPair} (e : direction u = direction v) :
    direction (first u) = direction (first v) ∧ direction (feedback u) = direction (feedback v) := by
  obtain ⟨hx, hc⟩ := ray_components e
  constructor
  · simp only [direction, first, J_negates_blochX, J_fixes_blochC, hx, hc]
  · simp only [direction, feedback, Q_fixes_blochX, Q_advances_blochC, controlAngle, hx, hc]

end SeedCore.L2_HistoryCoding240.Code

end

/-!
## R94. Najmniejszy stopień pojedynczego odczytu progowego

Przy ustalonym znaku X próbkujemy kąt C co π/60. Część rzeczywista sumy
zespolonej pozwala kodować niezależnie współczynniki cosinusa i sinusa.
Dowód dotyczy jednego stałego, ścisłego progu na tej siatce. Stopień
ogranicza najwyższą częstość, a nie liczbę niezerowych składników.
-/

noncomputable section

namespace SeedCore.L2_HistoryCoding240.Harmonic

open Finset SeedCore.L0_Seed

/-- R94. Jeden krok na siatce 120 faz. -/
def zeta : ℂ := rot (Real.pi / 60)

/-- R94. Postać wykładnicza obrotu SEED. -/
theorem rot_as_exp (t : ℝ) : rot t = Complex.exp (t * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold rot
  ring

/-- R94. Potęgowanie mnoży kąt przez indeks harmonicznej. -/
theorem rot_pow (t : ℝ) (m : ℕ) : rot t ^ m = rot (m * t) := by
  rw [rot_as_exp, rot_as_exp, ← Complex.exp_natCast_mul]
  push_cast
  rw [mul_assoc]

/-- R94. Zmiana początku siatki mnoży każdą fazę przez tę samą stałą. -/
theorem grid_phase (θ : ℝ) (k : ℕ) :
    rot (θ + k * (Real.pi / 60)) = rot θ * zeta ^ k := by
  rw [zeta, rot_pow, rot_as_exp, rot_as_exp, rot_as_exp, Complex.ofReal_add,
    add_mul, Complex.exp_add]

/-- R94. Siatka nie powtarza żadnej z pierwszych 120 faz. -/
theorem zeta_primitive : IsPrimitiveRoot zeta 120 := by
  have h : zeta = Complex.exp (2 * ↑Real.pi * Complex.I / (↑(120 : ℕ) : ℂ)) := by
    rw [zeta, rot_as_exp]
    congr 1
    push_cast
    ring
  rw [h]
  exact Complex.isPrimitiveRoot_exp 120 (by decide)

/-- R94, R106. Trzydziesta harmoniczna wykonuje ćwierćobrót. -/
theorem zeta_thirty : zeta ^ 30 = Complex.I := by
  rw [zeta, rot_pow, show (↑(30 : ℕ) : ℝ) * (Real.pi / 60) = Real.pi / 2 by
    push_cast; ring]
  simp [rot]

/-- R94. Sześćdziesiąta harmoniczna wykonuje półobrót. -/
theorem zeta_sixty : zeta ^ 60 = -1 := by
  rw [show 60 = 30 * 2 by decide, pow_mul, zeta_thirty, Complex.I_sq]

/-- R94. Zespolona suma harmonicznych o częstościach od 0 do d włącznie. -/
def fourier (d : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ m ∈ range (d + 1), a m * z ^ m

/-- R94. Pełny rzeczywisty wielomian trygonometryczny stopnia co najwyżej d. -/
def trig (d : ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ m ∈ range (d + 1), (a m * Real.cos (m * t) + b m * Real.sin (m * t))

/-- R94. Próbki na jednej pełnej siatce, z wyrazem stałym włącznie. -/
def onGrid (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ a : ℕ → ℂ, ∀ k : ℕ, k < 120 → (fourier d a (zeta ^ k)).re = f k

/-- R94. Część rzeczywista realizuje obie składowe każdej harmonicznej. -/
theorem fourier_re (d : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    (fourier d a (rot t)).re =
      trig d (fun m => (a m).re) (fun m => -(a m).im) t := by
  rw [fourier, Complex.re_sum, trig]
  refine sum_congr rfl fun m _ => ?_
  rw [rot_pow]
  simp only [rot, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- R94. Obrót argumentu można przenieść do współczynników. -/
theorem fourier_shift (d : ℕ) (a : ℕ → ℂ) (v z : ℂ) :
    fourier d (fun m => a m * v ^ m) z = fourier d a (v * z) := by
  simp only [fourier, mul_pow, mul_assoc]

/-- R94. Dokładna równoważność z klasą sinusów i cosinusów, także po
dowolnym wyborze kąta początkowego. -/
theorem onGrid_iff_trig (d : ℕ) (f : ℕ → ℝ) (θ : ℝ) :
    onGrid d f ↔ ∃ a b : ℕ → ℝ, ∀ k : ℕ, k < 120 →
      trig d a b (θ + k * (Real.pi / 60)) = f k := by
  constructor
  · rintro ⟨a, ha⟩
    let c (m : ℕ) := a m * rot (-θ) ^ m
    refine ⟨fun m => (c m).re, fun m => -(c m).im, fun k hk => ?_⟩
    have h : rot (-θ) * rot θ = 1 := by
      rw [rot_as_exp, rot_as_exp, ← Complex.exp_add, Complex.ofReal_neg, neg_mul,
        neg_add_cancel, Complex.exp_zero]
    rw [← fourier_re, grid_phase]
    unfold c
    rw [fourier_shift, ← mul_assoc, h, one_mul, ha k hk]
  · rintro ⟨a, b, hab⟩
    let c (m : ℕ) : ℂ := ↑(a m) - ↑(b m) * Complex.I
    refine ⟨fun m => c m * rot θ ^ m, fun k hk => ?_⟩
    rw [fourier_shift, ← grid_phase, fourier_re, ← hab k hk]
    simp [c]

/-- R94. Każda częstość m < 60 znika po pomnożeniu próbek przez (-1)^k
i zsumowaniu. Iloraz ciągu geometrycznego ma wykładnik 60 + m w (0,120). -/
theorem cancelled (m : ℕ) (hm : m < 60) :
    ∑ k ∈ range 120, ((-1 : ℂ) * zeta ^ m) ^ k = 0 := by
  rw [← zeta_sixty, ← pow_add]
  have h := zeta_primitive.pow_ne_one_of_pos_of_lt
    (show 60 + m ≠ 0 by omega) (by omega)
  rw [geom_sum_eq h, pow_right_comm, zeta_primitive.pow_eq_one, one_pow, sub_self, zero_div]

/-- R94. Ortogonalność dotyczy całej sumy, z dowolnymi współczynnikami. -/
theorem alternating_zero {d : ℕ} (hd : d < 60) (a : ℕ → ℂ) :
    ∑ k ∈ range 120, (-1 : ℂ) ^ k * fourier d a (zeta ^ k) = 0 := by
  simp only [fourier, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun m hm => ?_
  have h : m < 60 := by have := mem_range.mp hm; omega
  calc
    _ = a m * ∑ k ∈ range 120, ((-1 : ℂ) * zeta ^ m) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_pow, pow_right_comm zeta k m]
      ring
    _ = 0 := by rw [cancelled m h, mul_zero]

/-- R94. Rzeczywisty znak można wyciągnąć przed część rzeczywistą. -/
theorem signed_re (k : ℕ) (z : ℂ) :
    ((-1 : ℂ) ^ k * z).re = (-1 : ℝ) ^ k * z.re := by
  have h : (↑((-1 : ℝ) ^ k) : ℂ) = (-1 : ℂ) ^ k := by push_cast; rfl
  rw [← h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- R94. Odejmowanie jednego stałego progu nie zmienia sumy naprzemiennej. -/
theorem threshold_zero {d : ℕ} {f : ℕ → ℝ} (hd : d < 60) (hf : onGrid d f) (τ : ℝ) :
    ∑ k ∈ range 120, (-1 : ℝ) ^ k * (f k - τ) = 0 := by
  obtain ⟨a, ha⟩ := hf
  have h₀ : ∑ k ∈ range 120, (-1 : ℂ) ^ k = 0 := by
    simpa using cancelled 0 (by decide)
  have h : ∑ k ∈ range 120, (-1 : ℂ) ^ k * (fourier d a (zeta ^ k) - τ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, alternating_zero hd a, h₀, zero_mul, sub_zero]
  apply_fun Complex.re at h
  rw [Complex.re_sum, Complex.zero_re] at h
  refine Eq.trans (sum_congr rfl fun k hk => ?_) h
  rw [signed_re, Complex.sub_re, Complex.ofReal_re, ha k (mem_range.mp hk)]

/-- R94. Niemożliwość ścisłego rozdzielenia próbek przy dowolnym progu τ
i dowolnym wyborze orientacji znaku σ. -/
theorem threshold_impossible {d : ℕ} {f : ℕ → ℝ} (hd : d < 60) (hf : onGrid d f)
    (τ σ : ℝ) : ¬ ∀ k : ℕ, k < 120 → 0 < σ * ((-1 : ℝ) ^ k * (f k - τ)) := by
  have no_positive_sum {n : ℕ} (hn : 0 < n) (g : ℕ → ℝ)
      (hz : ∑ k ∈ range n, g k = 0) : ¬ ∀ k : ℕ, k < n → 0 < g k := by
    intro h
    have hp : 0 < ∑ k ∈ range n, g k :=
      Finset.sum_pos (fun k hk => h k (mem_range.mp hk)) ⟨0, mem_range.mpr hn⟩
    exact (ne_of_gt hp) hz
  refine no_positive_sum (n := 120) (by decide)
    (fun k => σ * ((-1 : ℝ) ^ k * (f k - τ))) ?_
  rw [← mul_sum, threshold_zero hd hf τ, mul_zero]

/-- R94. Wprost dla rzeczywistego wielomianu kąta C przy dowolnej fazie startowej. -/
theorem trig_threshold_impossible {d : ℕ} (hd : d < 60) (a b : ℕ → ℝ) (θ τ σ : ℝ) :
    ¬ ∀ k : ℕ, k < 120 → 0 < σ * ((-1 : ℝ) ^ k *
      (trig d a b (θ + k * (Real.pi / 60)) - τ)) := by
  let f (k : ℕ) := trig d a b (θ + k * (Real.pi / 60))
  exact threshold_impossible hd ((onGrid_iff_trig d f θ).mpr ⟨a, b, fun _ _ => rfl⟩) τ σ

/-- R94. Pełna suma częstości 0,…,59 na k-tej fazie. -/
def low (a : ℕ → ℂ) (k : ℕ) : ℂ := fourier 59 a (zeta ^ k)

/-- R94. Żadne współczynniki stopnia poniżej 60 nie dają 120 ściśle
naprzemiennych znaków. Wyraz stały może już zawierać przesunięcie progu. -/
theorem low_impossible (a : ℕ → ℂ) :
    ¬ ∀ k : ℕ, k < 120 → 0 < ((-1 : ℂ) ^ k * low a k).re := by
  have hf : onGrid 59 (fun k => (low a k).re) := ⟨a, fun _ _ => rfl⟩
  simpa only [signed_re, sub_zero, one_mul] using
    threshold_impossible (by decide) hf 0 1

/-- R94. Stopień 60 osiąga jednostkowy margines na każdej próbce. -/
theorem degree_sixty (k : ℕ) : ((-1 : ℂ) ^ k * (zeta ^ k) ^ 60).re = 1 := by
  rw [pow_right_comm, zeta_sixty, ← mul_pow]
  norm_num

/-- R94, R106. Współczynniki jednej harmonicznej. -/
def tone (m : ℕ) (c : ℂ) (j : ℕ) : ℂ := if j = m then c else 0

/-- R94, R106. Jawny świadek w tej samej klasie wielomianów. -/
theorem fourier_tone {m d : ℕ} (hm : m ≤ d) (c z : ℂ) :
    fourier d (tone m c) z = c * z ^ m := by
  rw [fourier, sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · simp [tone]
  · intro j _ hj
    simp [tone, hj]

/-- R94, R106. Dodawanie odczytów zachowuje ograniczenie stopnia. -/
theorem fourier_add (d : ℕ) (a b : ℕ → ℂ) (z : ℂ) :
    fourier d (fun m => a m + b m) z = fourier d a z + fourier d b z := by
  simp only [fourier, add_mul, sum_add_distrib]

/-- R94, R106. Mnożenie odczytu przez stałą zachowuje ograniczenie stopnia. -/
theorem fourier_scale (d : ℕ) (c : ℂ) (a : ℕ → ℂ) (z : ℂ) :
    fourier d (fun m => c * a m) z = c * fourier d a z := by
  simp only [fourier, mul_assoc, mul_sum]

/-- R94. Także dla dowolnego początku siatki i zadanego progu wystarcza
stopień 60 w rzeczywistej klasie sinusów i cosinusów. -/
theorem sharp_threshold (θ τ : ℝ) :
    ∃ a b : ℕ → ℝ, ∀ k : ℕ, k < 120 →
      (-1 : ℝ) ^ k * (trig 60 a b (θ + k * (Real.pi / 60)) - τ) = 1 := by
  let f (k : ℕ) := τ + ((zeta ^ k) ^ 60).re
  have hf : onGrid 60 f := by
    refine ⟨fun j => tone 0 τ j + tone 60 1 j, fun k _ => ?_⟩
    rw [fourier_add, fourier_tone (by decide : 0 ≤ 60), fourier_tone (le_refl 60)]
    simp [f]
  obtain ⟨a, b, hab⟩ := (onGrid_iff_trig 60 f θ).mp hf
  refine ⟨a, b, fun k hk => ?_⟩
  rw [hab k hk]
  simpa only [f, add_sub_cancel_left, signed_re] using degree_sixty k

end SeedCore.L2_HistoryCoding240.Harmonic

end

noncomputable section
namespace SeedCore.L2_HistoryCoding240.Code

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry
open SeedCore.L1_Clock12_60 SeedCore.L1_GeometricExtremaToClock SeedCore.L2_Memory240
open SeedCore.L2_HistoryCoding240.Switch (writes writes_of_preservesPair opposite_every_order)

/-! ### R92 i R95. Wspólna konstrukcja oraz konieczność chwili zapisu -/

/-- R92. Impulsy są ustalonymi izometriami także między próbami z różnych chwil.
Dla samego wykonania zapisu nie zakładamy wyboru gałęzi F. -/
theorem calibrated_writes {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (period : orderOf (phaseStep w) = 60) (r : Reference) (p : HistoryBits → SeedPair)
    (h : ∀ i, spec r i (p i)) :
    writes g p 30 first flipA ∧ writes g p 30 second flipB := by
  obtain ⟨a,b,t⟩ := calibrated_actions adm period r p h
  exact ⟨writes_of_preservesPair a (fun i => (t i 0 (.inl rfl)).1) (fun i => (t i 30 (.inr rfl)).1),
    writes_of_preservesPair b (fun i => (t i 0 (.inl rfl)).2) (fun i => (t i 30 (.inr rfl)).2)⟩

/-- R92. Zapis przy kroku bazowym. Ten sam operator drugiego bitu
w chwili 15 zmienia odczyt czasu na 45, zgodnie z `second_at_quarter`. -/
theorem both_opposite (r : Reference) (p : HistoryBits → SeedPair)
    (h : ∀ i, spec r i (p i)) :
    writes evolve p 30 first flipA ∧ writes evolve p 30 second flipB :=
  calibrated_writes (admissible_F target) target_order r p h

/-- R90, R92, R96. W skonstruowanym kodzie wspólny czytnik działa bez
numeru chwili. Istnienie dwóch zapisów w 0 i k jest równoważne k = 30
w przedziale otwartym jednego obiegu. W prawo rozważamy dowolne impulsy
spełniające warunki próby, w lewo wystarczają dwie stałe izometrie. -/
theorem write_iff {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) (period : orderOf (phaseStep w) = 60) (r : Reference)
    (p : HistoryBits → SeedPair) (h : ∀ i, spec r i (p i))
    (k : ℕ) (lo : 0 < k) (hi : k < 60) :
    (∃ a b, writes g p k a flipA ∧ writes g p k b flipB) ↔ k = 30 := by
  constructor
  · rintro ⟨a,b,wa,wb⟩
    exact opposite_every_order adm period p (fun i => (h i).1) a b (wordRead r)
      (fun i => ⟨history_read adm sel period r i _ (h i) 0,
        history_read adm sel period r i _ (h i) 30⟩) k lo hi wa wb
  · rintro rfl
    exact ⟨first, second, calibrated_writes adm period r p h⟩

/-- R92. Świadek obejmuje oba maksima, dekoder każdej pozycji i ostry warunek
drugiego zapisu. Momenty impulsów są częścią zadanego sterowania. -/
theorem sharp60 :
    ∃ (r : Reference) (p : HistoryBits → SeedPair),
      (∀ i, spec r i (p i) ∧ bestReadings evolve (p i) 20 15) ∧
      (∀ i j, readAt r (direction (evolve^[j] (p i))) = (i, ⟨j % 60, by omega⟩)) ∧
      ∀ k : ℕ, 0 < k → k < 60 →
        ((∃ a b, writes evolve p k a flipA ∧ writes evolve p k b flipB) ↔ k = 30) := by
  obtain ⟨r⟩ := reference_exists
  choose p hp using starts r
  exact ⟨r, p, fun i => ⟨hp i, preserve_shapes r i _ (hp i)⟩,
    fun i j => decode r i _ (hp i) j,
    write_iff (admissible_F target) (fun _ => rfl) target_order r p hp⟩

/-- R95. Jedna kalibracja przechodzi od dwóch ekstremów i rzędu 60
do czterech przygotowań. Zmiana drugiego bitu przy dowolnym takcie wymaga
sterowania zwrotnego. Stały impuls działa bez zmiany chwili w 0 i 30. -/
theorem code_from_maxima {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q)
    (period : orderOf (phaseStep w) = 60) :
    ∃ (r : Reference) (d : ℕ) (z : HistoryBits → SeedPair),
      r.u = Q (-(blochC u).arg / 2) u ∧ blochX r.u = blochX u ∧
      d < 60 ∧ d.Coprime 60 ∧ phaseStep target ^ d = phaseStep w ∧
      (∀ i, spec r i (z i) ∧ bestReadings g (z i) p q) ∧
      (∀ i j, calibrated r d (direction (g^[j] (z i))) = (i, ⟨j % 60, by omega⟩)) ∧
      (∀ i j, calibrated r d (direction (first (g^[j] (z i)))) = (flipA i, ⟨j % 60, by omega⟩)) ∧
      (∀ i j, calibrated r d (direction (feedback (g^[j] (z i)))) = (flipB i, ⟨j % 60, by omega⟩)) ∧
      (writes g z 30 first flipA ∧ writes g z 30 second flipB) ∧
      ∀ k : ℕ, 0 < k → k < 60 →
        ((∃ a b, writes g z k a flipA ∧ writes g z k b flipB) ↔ k = 30) := by
  obtain ⟨sel,r,hr,hx,_⟩ := from_maxima adm u hu p q mx
  obtain ⟨d,lt,co,step⟩ := cycle_generator period
  choose z hz using starts r
  exact ⟨r,d,z,hr,hx,lt,co,step,
    fun i => ⟨hz i, transfer_shapes adm u hu p q mx _ (hz i).1 (start_tilt r i _ (hz i))⟩,
    fun i j => calibrated_read adm sel co step r i _ (hz i) j,
    fun i j => calibrated_first adm sel co step r i _ (hz i) j,
    fun i j => calibrated_switch adm sel co step r i _ (hz i) j,
    calibrated_writes adm period r z hz, write_iff adm sel period r z hz⟩

end SeedCore.L2_HistoryCoding240.Code
end

/-! ## Kontrola aksjomatów -/

#print axioms SeedCore.L2_HistoryCoding240.Storage.cycle_order
#print axioms SeedCore.L2_HistoryCoding240.Storage.two_returns
#print axioms SeedCore.L2_HistoryCoding240.Storage.memory_bound
#print axioms SeedCore.L2_HistoryCoding240.Storage.iterate_X
#print axioms SeedCore.L2_HistoryCoding240.Storage.return_readings
#print axioms SeedCore.L2_HistoryCoding240.Storage.readSlot
#print axioms SeedCore.L2_HistoryCoding240.Storage.read_return
#print axioms SeedCore.L2_HistoryCoding240.Storage.sharp_storage
#print axioms SeedCore.L2_HistoryCoding240.Storage.storage_iff
#print axioms SeedCore.L2_HistoryCoding240.Storage.pulse
#print axioms SeedCore.L2_HistoryCoding240.Storage.pulse_iff
#print axioms SeedCore.L2_HistoryCoding240.Storage.advance
#print axioms SeedCore.L2_HistoryCoding240.Storage.advance_iterate
#print axioms SeedCore.L2_HistoryCoding240.Storage.advance_returns
#print axioms SeedCore.L2_HistoryCoding240.Storage.tick
#print axioms SeedCore.L2_HistoryCoding240.Storage.autonomous_counter
#print axioms SeedCore.L2_HistoryCoding240.Storage.autonomous_sharp
#print axioms SeedCore.L2_HistoryCoding240.Capacity.trace2
#print axioms SeedCore.L2_HistoryCoding240.Capacity.alternating
#print axioms SeedCore.L2_HistoryCoding240.Capacity.weight
#print axioms SeedCore.L2_HistoryCoding240.Capacity.mode_identity
#print axioms SeedCore.L2_HistoryCoding240.Capacity.recurrence
#print axioms SeedCore.L2_HistoryCoding240.Capacity.positive_weights
#print axioms SeedCore.L2_HistoryCoding240.Capacity.no_six
#print axioms SeedCore.L2_HistoryCoding240.Capacity.rot_quadratic
#print axioms SeedCore.L2_HistoryCoding240.Capacity.clock_cosine
#print axioms SeedCore.L2_HistoryCoding240.Capacity.long_period
#print axioms SeedCore.L2_HistoryCoding240.Capacity.any_window
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.readout
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.trace_readout
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.recenter
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.interpolate_five
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.five_samples
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.clock_step
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.sampled_five
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.level
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.valid
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.complete
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.both_harmonics
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.count_valid
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.motion
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.observe
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.observe_motion
#print axioms SeedCore.L2_HistoryCoding240.FiveWords.prepared_start
#print axioms SeedCore.L2_HistoryCoding240.Capacity.six_samples_iff
#print axioms SeedCore.L2_HistoryCoding240.Switch.P
#print axioms SeedCore.L2_HistoryCoding240.Switch.unit
#print axioms SeedCore.L2_HistoryCoding240.Switch.trial
#print axioms SeedCore.L2_HistoryCoding240.Switch.writes
#print axioms SeedCore.L2_HistoryCoding240.Switch.writes_of_preservesPair
#print axioms SeedCore.L2_HistoryCoding240.Switch.signs
#print axioms SeedCore.L2_HistoryCoding240.Switch.sign_exchange
#print axioms SeedCore.L2_HistoryCoding240.Switch.upper
#print axioms SeedCore.L2_HistoryCoding240.Switch.atOneTime
#print axioms SeedCore.L2_HistoryCoding240.Switch.chord
#print axioms SeedCore.L2_HistoryCoding240.Switch.upper_unique
#print axioms SeedCore.L2_HistoryCoding240.Switch.one_angle
#print axioms SeedCore.L2_HistoryCoding240.Switch.loose
#print axioms SeedCore.L2_HistoryCoding240.Switch.readLoose
#print axioms SeedCore.L2_HistoryCoding240.Switch.four_loose
#print axioms SeedCore.L2_HistoryCoding240.Switch.changed_interval
#print axioms SeedCore.L2_HistoryCoding240.Switch.half
#print axioms SeedCore.L2_HistoryCoding240.Switch.turn
#print axioms SeedCore.L2_HistoryCoding240.Switch.turn_twice
#print axioms SeedCore.L2_HistoryCoding240.Switch.dot
#print axioms SeedCore.L2_HistoryCoding240.Switch.det
#print axioms SeedCore.L2_HistoryCoding240.Switch.selfError
#print axioms SeedCore.L2_HistoryCoding240.Switch.pairError
#print axioms SeedCore.L2_HistoryCoding240.Switch.lag_self
#print axioms SeedCore.L2_HistoryCoding240.Switch.lag_cross
#print axioms SeedCore.L2_HistoryCoding240.Switch.square_lower
#print axioms SeedCore.L2_HistoryCoding240.Switch.same_side
#print axioms SeedCore.L2_HistoryCoding240.Switch.stability
#print axioms SeedCore.L2_HistoryCoding240.Switch.gate
#print axioms SeedCore.L2_HistoryCoding240.Switch.gate_comp
#print axioms SeedCore.L2_HistoryCoding240.Switch.swapped
#print axioms SeedCore.L2_HistoryCoding240.Switch.two_switch_bound
#print axioms SeedCore.L2_HistoryCoding240.Switch.chord_zero
#print axioms SeedCore.L2_HistoryCoding240.Switch.no_two_switches
#print axioms SeedCore.L2_HistoryCoding240.Switch.roll
#print axioms SeedCore.L2_HistoryCoding240.Switch.lag_formula
#print axioms SeedCore.L2_HistoryCoding240.Switch.swap_rigid
#print axioms SeedCore.L2_HistoryCoding240.Switch.matchLag
#print axioms SeedCore.L2_HistoryCoding240.Switch.paired
#print axioms SeedCore.L2_HistoryCoding240.Switch.unit_ray
#print axioms SeedCore.L2_HistoryCoding240.Switch.d2_chord
#print axioms SeedCore.L2_HistoryCoding240.Switch.one_angle_ray
#print axioms SeedCore.L2_HistoryCoding240.Switch.same_interval
#print axioms SeedCore.L2_HistoryCoding240.Switch.writes_of_d2
#print axioms SeedCore.L2_HistoryCoding240.Switch.writes_of_direction_isometry
#print axioms SeedCore.L2_HistoryCoding240.Switch.mapLag
#print axioms SeedCore.L2_HistoryCoding240.Switch.axis_sign
#print axioms SeedCore.L2_HistoryCoding240.Switch.iter_read
#print axioms SeedCore.L2_HistoryCoding240.Switch.iter_direction
#print axioms SeedCore.L2_HistoryCoding240.Switch.record_eq
#print axioms SeedCore.L2_HistoryCoding240.Switch.phase_unit
#print axioms SeedCore.L2_HistoryCoding240.Switch.half_of_even
#print axioms SeedCore.L2_HistoryCoding240.Switch.nonreal_limit
#print axioms SeedCore.L2_HistoryCoding240.Switch.memory_limit
#print axioms SeedCore.L2_HistoryCoding240.Switch.halfway
#print axioms SeedCore.L2_HistoryCoding240.Switch.off_axis
#print axioms SeedCore.L2_HistoryCoding240.Switch.opposite_every_order
#print axioms SeedCore.L2_HistoryCoding240.Switch.opposite_of_direction
#print axioms SeedCore.L2_HistoryCoding240.Switch.only_opposite
#print axioms SeedCore.L2_HistoryCoding240.Switch.memory60
#print axioms SeedCore.L2_HistoryCoding240.Code.Reference
#print axioms SeedCore.L2_HistoryCoding240.Code.target
#print axioms SeedCore.L2_HistoryCoding240.Code.evolve
#print axioms SeedCore.L2_HistoryCoding240.Code.zeta
#print axioms SeedCore.L2_HistoryCoding240.Code.rot_as_exp
#print axioms SeedCore.L2_HistoryCoding240.Code.dial_angle
#print axioms SeedCore.L2_HistoryCoding240.Code.half_step
#print axioms SeedCore.L2_HistoryCoding240.Code.fine_order
#print axioms SeedCore.L2_HistoryCoding240.Code.target_order
#print axioms SeedCore.L2_HistoryCoding240.Code.unit_rot
#print axioms SeedCore.L2_HistoryCoding240.Code.reference_angle
#print axioms SeedCore.L2_HistoryCoding240.Code.from_maxima
#print axioms SeedCore.L2_HistoryCoding240.Code.reference_exists
#print axioms SeedCore.L2_HistoryCoding240.Code.live
#print axioms SeedCore.L2_HistoryCoding240.Code.real_dial
#print axioms SeedCore.L2_HistoryCoding240.Code.startX
#print axioms SeedCore.L2_HistoryCoding240.Code.startC
#print axioms SeedCore.L2_HistoryCoding240.Code.spec
#print axioms SeedCore.L2_HistoryCoding240.Code.first
#print axioms SeedCore.L2_HistoryCoding240.Code.second
#print axioms SeedCore.L2_HistoryCoding240.Code.first_isometry
#print axioms SeedCore.L2_HistoryCoding240.Code.second_isometry
#print axioms SeedCore.L2_HistoryCoding240.Code.second_action
#print axioms SeedCore.L2_HistoryCoding240.Code.pulse_involutions
#print axioms SeedCore.L2_HistoryCoding240.Code.start_spec
#print axioms SeedCore.L2_HistoryCoding240.Code.first_write
#print axioms SeedCore.L2_HistoryCoding240.Code.second_write
#print axioms SeedCore.L2_HistoryCoding240.Code.starts
#print axioms SeedCore.L2_HistoryCoding240.Code.start_tilt
#print axioms SeedCore.L2_HistoryCoding240.Code.preserve_shapes
#print axioms SeedCore.L2_HistoryCoding240.Code.point
#print axioms SeedCore.L2_HistoryCoding240.Code.point_eq_iff
#print axioms SeedCore.L2_HistoryCoding240.Code.ray_components
#print axioms SeedCore.L2_HistoryCoding240.Code.iterate_axis
#print axioms SeedCore.L2_HistoryCoding240.Code.iterate_axis_F
#print axioms SeedCore.L2_HistoryCoding240.Code.iterate_dial
#print axioms SeedCore.L2_HistoryCoding240.Code.position
#print axioms SeedCore.L2_HistoryCoding240.Code.position_formula
#print axioms SeedCore.L2_HistoryCoding240.Code.at_tick
#print axioms SeedCore.L2_HistoryCoding240.Code.after_lap
#print axioms SeedCore.L2_HistoryCoding240.Code.reduce_tick
#print axioms SeedCore.L2_HistoryCoding240.Code.encode
#print axioms SeedCore.L2_HistoryCoding240.Code.labels_distinct
#print axioms SeedCore.L2_HistoryCoding240.Code.code_size
#print axioms SeedCore.L2_HistoryCoding240.Code.readAt
#print axioms SeedCore.L2_HistoryCoding240.Code.read_encode
#print axioms SeedCore.L2_HistoryCoding240.Code.read_position
#print axioms SeedCore.L2_HistoryCoding240.Code.decode
#print axioms SeedCore.L2_HistoryCoding240.Code.ready
#print axioms SeedCore.L2_HistoryCoding240.Code.both_orders
#print axioms SeedCore.L2_HistoryCoding240.Code.axis_factor
#print axioms SeedCore.L2_HistoryCoding240.Code.first_transport
#print axioms SeedCore.L2_HistoryCoding240.Code.reverse_factors
#print axioms SeedCore.L2_HistoryCoding240.Code.second_transport
#print axioms SeedCore.L2_HistoryCoding240.Code.calibrated_actions
#print axioms SeedCore.L2_HistoryCoding240.Code.flip_first_any
#print axioms SeedCore.L2_HistoryCoding240.Code.reversed_tick
#print axioms SeedCore.L2_HistoryCoding240.Code.second_at_quarter
#print axioms SeedCore.L2_HistoryCoding240.Code.second_keeps_time_iff
#print axioms SeedCore.L2_HistoryCoding240.Code.cycle_generator
#print axioms SeedCore.L2_HistoryCoding240.Code.generator_odd
#print axioms SeedCore.L2_HistoryCoding240.Code.tickMap
#print axioms SeedCore.L2_HistoryCoding240.Code.unmap
#print axioms SeedCore.L2_HistoryCoding240.Code.unmap_mul
#print axioms SeedCore.L2_HistoryCoding240.Code.undo_tick
#print axioms SeedCore.L2_HistoryCoding240.Code.remap
#print axioms SeedCore.L2_HistoryCoding240.Code.tick_permutation
#print axioms SeedCore.L2_HistoryCoding240.Code.arbitrary_tick
#print axioms SeedCore.L2_HistoryCoding240.Code.calibrated
#print axioms SeedCore.L2_HistoryCoding240.Code.calibrated_position
#print axioms SeedCore.L2_HistoryCoding240.Code.calibrated_read
#print axioms SeedCore.L2_HistoryCoding240.Code.calibrated_first
#print axioms SeedCore.L2_HistoryCoding240.Code.calibrated_quarter
#print axioms SeedCore.L2_HistoryCoding240.Code.basisTick
#print axioms SeedCore.L2_HistoryCoding240.Code.frameMap
#print axioms SeedCore.L2_HistoryCoding240.Code.frameWeight
#print axioms SeedCore.L2_HistoryCoding240.Code.tick_in_frame
#print axioms SeedCore.L2_HistoryCoding240.Code.frame_det
#print axioms SeedCore.L2_HistoryCoding240.Code.frame_sub
#print axioms SeedCore.L2_HistoryCoding240.Code.frame_volume
#print axioms SeedCore.L2_HistoryCoding240.Code.shape_factors
#print axioms SeedCore.L2_HistoryCoding240.Code.frame_weight_sq
#print axioms SeedCore.L2_HistoryCoding240.Code.transfer_shapes
#print axioms SeedCore.L2_HistoryCoding240.Code.controlAngle
#print axioms SeedCore.L2_HistoryCoding240.Code.feedback
#print axioms SeedCore.L2_HistoryCoding240.Code.norm_feedback
#print axioms SeedCore.L2_HistoryCoding240.Code.half_power
#print axioms SeedCore.L2_HistoryCoding240.Code.opposite_tick
#print axioms SeedCore.L2_HistoryCoding240.Code.power_at
#print axioms SeedCore.L2_HistoryCoding240.Code.real_power
#print axioms SeedCore.L2_HistoryCoding240.Code.power_decision
#print axioms SeedCore.L2_HistoryCoding240.Code.harmonic_bit
#print axioms SeedCore.L2_HistoryCoding240.Code.switch_step
#print axioms SeedCore.L2_HistoryCoding240.Code.feedback_position
#print axioms SeedCore.L2_HistoryCoding240.Code.feedback_any
#print axioms SeedCore.L2_HistoryCoding240.Code.feedback_decoded
#print axioms SeedCore.L2_HistoryCoding240.Code.calibrated_switch
#print axioms SeedCore.L2_HistoryCoding240.Code.reordered_read
#print axioms SeedCore.L2_HistoryCoding240.Code.wordRead
#print axioms SeedCore.L2_HistoryCoding240.Code.history_read
#print axioms SeedCore.L2_HistoryCoding240.Code.pulse_descends
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.zeta
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.rot_as_exp
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.rot_pow
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.grid_phase
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.zeta_primitive
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.zeta_thirty
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.zeta_sixty
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.fourier
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.trig
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.onGrid
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.fourier_re
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.fourier_shift
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.onGrid_iff_trig
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.cancelled
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.alternating_zero
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.signed_re
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.threshold_zero
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.threshold_impossible
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.trig_threshold_impossible
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.low
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.low_impossible
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.degree_sixty
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.tone
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.fourier_tone
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.fourier_add
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.fourier_scale
#print axioms SeedCore.L2_HistoryCoding240.Harmonic.sharp_threshold
#print axioms SeedCore.L2_HistoryCoding240.Code.calibrated_writes
#print axioms SeedCore.L2_HistoryCoding240.Code.both_opposite
#print axioms SeedCore.L2_HistoryCoding240.Code.write_iff
#print axioms SeedCore.L2_HistoryCoding240.Code.sharp60
#print axioms SeedCore.L2_HistoryCoding240.Code.code_from_maxima
