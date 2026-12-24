import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.SetTheory.Cardinal.Finite
import SeedCore.L0_RayActionAndPhaseSymmetry
import SeedCore.L1_Clock12_60
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fala 30B · I.2 i I.3 · od ekstremów do okresu wskazówki

R24 opisuje ramę wektorów zaczepionych w zerze, R26 objętość z trzech
różnic. Wspólny start i dwa odstępy to warunki doboru obserwacji.
Kryterium `bestReadings` porównuje z innymi dopuszczalnymi mapami,
bez wpisywania oczekiwanego kąta ani okresu. R79 dopuszcza dowolny stały
kąt. W wariancie próbkowanym ustalamy kąt π/n i krótkie odstępy.
Okres odczytu C nie wyznacza skali czasu fizycznego ani fazy amplitud.
-/

/-!
## I.3 — autonomiczne etykiety cyklu i dwa warunkowe minima

R14 wyprowadza współrzędne CRT z równości obserwowanych etykiet. Typy wartości
mogą być różne i nie muszą mieć struktury algebraicznej. Liczymy kanały odczytu.
R22 rozróżnia zwroty pojedynczego kroku. W R30 i R81 podzielność przez 12
pochodzi z odrębnego argumentu o rzędach. Dla trzech zorientowanych kanałów minimum to 60. Bez orientacji wystarcza 30.
-/

set_option autoImplicit false

namespace SeedCore.L1_GeometricExtremaToClock.Channels

variable {n : ℕ} {A B D E : Type}

/-- R14. Równe odczyty mają równe następniki. -/
def Predictable (a : ZMod n → A) : Prop :=
  ∀ x y, a x = a y → a (x + 1) = a (y + 1)

/-- R14. Dowolne dwa osiągane odczyty można zrealizować równocześnie. -/
def Free (a : ZMod n → A) (b : ZMod n → B) : Prop :=
  ∀ x y, ∃ t, a t = a x ∧ b t = b y

/-- R14. Etykieta rozróżnia co najmniej dwie chwile. -/
def Varies (a : ZMod n → A) : Prop :=
  ∃ x y, a x ≠ a y

/-- R14. Dwa autonomiczne odczyty składają się na jednoznaczny adres chwili. -/
structure Split (a : ZMod n → A) (b : ZMod n → B) : Prop where
  left : Predictable a
  right : Predictable b
  free : Free a b
  exact' : ∀ x y, a x = a y → b x = b y → x = y

/-- R14. Dwa niezależne odczyty zachowują łącznie dokładnie rozróżnienia etykiety. -/
structure Refines (a : ZMod n → A) (d : ZMod n → D) (f : ZMod n → E) : Prop where
  left : Predictable d
  right : Predictable f
  independent : Free d f
  faithful : ∀ x y, a x = a y ↔ d x = d y ∧ f x = f y

/-- R14. Etykieta jest zmienna i nie rozkłada się na dwa zmienne, niezależne odczyty. -/
def Indivisible (a : ZMod n → A) : Prop :=
  Varies a ∧ ∀ (U V : Type) (d : ZMod n → U) (f : ZMod n → V),
    Refines a d f → Varies d → Varies f → False

/-- R14. Idempotent odtwarza relację równości etykiet, z dowolnymi nazwami wartości. -/
def Represents (a : ZMod n → A) (e : ZMod n) : Prop :=
  e * e = e ∧ ∀ x y, a x = a y ↔ e * x = e * y

/-- R14. Minimalność niezerowego idempotentu względem zawierania projekcji. -/
def Primary (e : ZMod n) : Prop :=
  e ≠ 0 ∧ e * e = e ∧ ∀ f : ZMod n, f * f = f → f * e = f → f = 0 ∨ f = e

section SingleLabel

variable {a : ZMod n → A} {b : ZMod n → B} {d : ZMod n → D} {f : ZMod n → E}
  {e p : ZMod n}

private theorem shift_eq (hn : n ≠ 0) (ha : Predictable a) {x y : ZMod n}
    (h : a x = a y) (t : ZMod n) : a (x + t) = a (y + t) := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective t
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [Nat.cast_succ, ← add_assoc] using ha _ _ ih

private theorem combine_eq (hn : n ≠ 0) (ha : Predictable a) {x y u v : ZMod n}
    (h : a x = a y) (g : a u = a v) : a (x + u) = a (y + v) := by
  rw [shift_eq hn ha h, add_comm y u, shift_eq hn ha g, add_comm v y]

private theorem contained (he : Represents a e) (hp : Represents b p)
    (h : ∀ x y, a x = a y → b x = b y) : p * e = p := by
  have eq : a e = a 1 := (he.2 e 1).mpr (by rw [he.1, mul_one])
  simpa only [mul_one] using (hp.2 e 1).mp (h e 1 eq)

private theorem unique_rep (he : Represents a e) (hp : Represents a p) : e = p := by
  have h := contained hp he (fun _ _ => id)
  have g := contained he hp (fun _ _ => id)
  exact h.symm.trans ((mul_comm e p).trans g)

/-- R14. Sam rozkład na dwa autonomiczne odczyty wymusza jednoznaczny idempotent.
Jego wartość otrzymujemy, łącząc pierwszy odczyt z chwili 1 z drugim odczytem z chwili 0. -/
theorem split_idempotent (hn : n ≠ 0) (s : Split a b) :
    ∃! e : ZMod n, Represents a e := by
  have : NeZero n := ⟨hn⟩
  let r (x : ZMod n) := (s.free x 0).choose
  have keep (x) : a (r x) = a x := (s.free x 0).choose_spec.1
  have clear (x) : b (r x) = b 0 := (s.free x 0).choose_spec.2
  have add (x y) : r (x + y) = r x + r y := by
    apply s.exact'
    · exact (keep _).trans (combine_eq hn s.left (keep x) (keep y)).symm
    · rw [clear, combine_eq hn s.right (clear x) (clear y), zero_add]
  have mul (x) : r x = r 1 * x := by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
    induction k with
    | zero =>
      rw [Nat.cast_zero, mul_zero]
      exact s.exact' _ _ (keep 0) (clear 0)
    | succ k ih => rw [Nat.cast_succ, add, ih, mul_add, mul_one]
  have hr : Represents a (r 1) := by
    constructor
    · rw [← mul (r 1)]
      exact s.exact' _ _ (keep _) ((clear _).trans (clear _).symm)
    · intro x y
      rw [← mul x, ← mul y]
      exact ⟨fun h => s.exact' _ _ ((keep x).trans (h.trans (keep y).symm))
        ((clear x).trans (clear y).symm),
        fun h => (keep x).symm.trans ((congrArg a h).trans (keep y))⟩
  exact ⟨r 1, hr, fun _ hp => unique_rep hp hr⟩

private theorem projection_varies (he : Represents a e) : Varies a ↔ e ≠ 0 := by
  constructor
  · rintro ⟨x, y, h⟩ rfl
    exact h ((he.2 x y).mpr (by rw [zero_mul, zero_mul]))
  · refine fun h => ⟨1, 0, fun eq => h ?_⟩
    simpa only [mul_one, mul_zero] using (he.2 1 0).mp eq

private theorem projection_predictable (e : ZMod n) : Predictable (fun x => e * x) := by
  intro x y h
  dsimp only at h ⊢
  rw [mul_add, mul_add, h]

-- Każda podprojekcja rozcina etykietę na dwie rozłączne składowe.
private theorem projection_refines (he : Represents a e) (hp : p * p = p)
    (hle : p * e = p) : Refines a (fun x => p * x) (fun x => (e - p) * x) := by
  have ortho : p * (e - p) = 0 := by rw [mul_sub, hle, hp, sub_self]
  have idem : (e - p) * (e - p) = e - p := by
    rw [sub_mul, ortho, sub_zero, mul_sub, he.1, mul_comm e p, hle]
  refine ⟨projection_predictable _, projection_predictable _, ?_, ?_⟩
  · intro x y
    refine ⟨p * x + (e - p) * y, ?_, ?_⟩ <;> dsimp only
    · rw [mul_add, ← mul_assoc, hp, ← mul_assoc, ortho, zero_mul, add_zero]
    · rw [mul_add, ← mul_assoc, mul_comm _ p, ortho, zero_mul, zero_add, ← mul_assoc, idem]
  · intro x y
    rw [he.2, sub_mul, sub_mul]
    constructor
    · intro h
      have g : p * x = p * y := by
        simpa only [← mul_assoc, hle] using congrArg (p * ·) h
      exact ⟨g, by rw [h, g]⟩
    · rintro ⟨g, h⟩
      rw [g] at h
      exact sub_left_inj.mp h

private theorem complement_split (he : Represents a e) :
    Split a (fun x => (1 - e) * x) := by
  have ident : Represents (fun x : ZMod n => x) 1 :=
    ⟨one_mul _, fun x y => by rw [one_mul, one_mul]⟩
  have r := projection_refines ident he.1 (mul_one e)
  refine ⟨?_, r.right, ?_, ?_⟩
  · intro x y h
    exact (he.2 _ _).mpr (r.left x y ((he.2 x y).mp h))
  · intro x y
    obtain ⟨t, ht, hb⟩ := r.independent x y
    exact ⟨t, (he.2 t x).mpr ht, hb⟩
  · intro x y h g
    exact (r.faithful x y).mpr ⟨(he.2 x y).mp h, g⟩

/-- R14. Istnienie autonomicznego dopełnienia jest równoważne istnieniu
jednoznacznego idempotentu reprezentującego obserwowaną etykietę. -/
theorem autonomy_iff (hn : n ≠ 0) (a : ZMod n → A) :
    (∃ (U : Type) (b : ZMod n → U), Split a b) ↔ ∃! e : ZMod n, Represents a e := by
  constructor
  · rintro ⟨_, _, s⟩
    exact split_idempotent hn s
  · rintro ⟨e, he, _⟩
    exact ⟨ZMod n, _, complement_split he⟩

private theorem extend_split (s : Split a b) (r : Refines a d f) :
    Split d (fun x => (f x, b x)) := by
  refine ⟨r.left, ?_, ?_, ?_⟩
  · intro x y h
    exact Prod.ext (r.right x y (congrArg Prod.fst h)) (s.right x y (congrArg Prod.snd h))
  · intro x y
    obtain ⟨u, h, k⟩ := r.independent x y
    obtain ⟨t, g, l⟩ := s.free u y
    obtain ⟨hd, hf⟩ := (r.faithful t u).mp g
    exact ⟨t, hd.trans h, Prod.ext (hf.trans k) l⟩
  · intro x y h g
    exact s.exact' _ _ ((r.faithful x y).mpr ⟨h, congrArg Prod.fst g⟩) (congrArg Prod.snd g)

/-- R14. Nierozkładalność obserwowanej etykiety jest równoważna minimalności
jej projekcji. Kierunek odwrotny obejmuje rozkłady o dowolnych typach wartości. -/
theorem indivisible_iff_primary (hn : n ≠ 0) (he : Represents a e) :
    Indivisible a ↔ Primary e := by
  constructor
  · rintro ⟨varies, atomic⟩
    refine ⟨(projection_varies he).mp varies, he.1, ?_⟩
    intro p hp hle
    by_cases hz : p = 0
    · exact Or.inl hz
    right
    by_contra hne
    apply atomic _ _ _ _ (projection_refines he hp hle)
    · exact ⟨1, 0, by simpa only [mul_one, mul_zero] using hz⟩
    · exact ⟨1, 0, by simpa only [mul_one, mul_zero, ne_eq, sub_eq_zero] using Ne.symm hne⟩
  · rintro ⟨hne, _, minimal⟩
    refine ⟨(projection_varies he).mpr hne, ?_⟩
    intro U V u v r hu hv
    obtain ⟨p, hp, _⟩ := split_idempotent hn (extend_split (complement_split he) r)
    have hle := contained he hp (fun x y h => ((r.faithful x y).mp h).1)
    have eq := (minimal p hp.1 hle).resolve_left ((projection_varies hp).mp hu)
    obtain ⟨x, y, hxy⟩ := hv
    obtain ⟨t, hx, hy⟩ := r.independent x y
    have ht := (hp.2 t x).mp hx
    rw [eq] at ht
    have g := ((r.faithful t x).mp ((he.2 t x).mpr ht)).2
    exact hxy (g.symm.trans hy)

end SingleLabel

/-- R14. Indeksy pełnego rozkładu cyklu to różne dzielniki pierwsze okresu. -/
abbrev Factors (n : ℕ) := ↥n.primeFactors

/-- R14. Pełna potęga liczby pierwszej w rozkładzie okresu. -/
def side (p : Factors n) : ℕ := p.val ^ n.factorization p.val

/-- R14. Kanoniczne współrzędne resztowe cyklu w konwencji SEED. -/
noncomputable def splitClock (hn : n ≠ 0) : ZMod n ≃+* ((p : Factors n) → ZMod (side p)) :=
  ZMod.equivPi n hn

/-- R14. Idempotent wybierający dokładnie jedną składową CRT. -/
noncomputable def beam (hn : n ≠ 0) (p : Factors n) : ZMod n :=
  (splitClock hn).symm fun q => if q = p then 1 else 0

private theorem side_exponent (p : Factors n) : 0 < n.factorization p.val := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp p.property
  exact hp.factorization_pos_of_dvd hn hd

private theorem side_ge_prime (p : Factors n) : p.val ≤ side p := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  exact Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ (side_exponent p).ne')

private theorem side_injective : Function.Injective (@side n) := by
  intro p q eq
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hq := Nat.prime_of_mem_primeFactors q.property
  have hd : p.val ∣ side p := dvd_pow_self _ (side_exponent p).ne'
  rw [eq] at hd
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

private theorem side_local (p : Factors n) : IsLocalRing (ZMod (side p)) := by
  have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have : NeZero (n.factorization p.val) := ⟨(side_exponent p).ne'⟩
  unfold side
  infer_instance

-- W każdym lokalnym pierścieniu reszt idempotent jest zerem albo jedynką.
private theorem bit (hn : n ≠ 0) {e : ZMod n} (he : e * e = e) (p : Factors n) :
    splitClock hn e p = 0 ∨ splitClock hn e p = 1 := by
  have : IsLocalRing (ZMod (side p)) := side_local p
  have h := congrArg (splitClock hn) he
  rw [map_mul] at h
  have hh : splitClock hn e p * splitClock hn e p = splitClock hn e p := congrFun h p
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (splitClock hn e p) with u | u
  · right
    exact u.mul_left_cancel (hh.trans (mul_one _).symm)
  · left
    apply u.mul_left_cancel
    rw [sub_mul, one_mul, hh, sub_self, mul_zero]

private theorem select_beam (hn : n ≠ 0) (p q : Factors n) :
    splitClock hn (beam hn p) q = if q = p then 1 else 0 := by
  rw [beam, RingEquiv.apply_symm_apply]

private theorem beam_ne_zero (hn : n ≠ 0) (p : Factors n) : beam hn p ≠ 0 := by
  have : IsLocalRing (ZMod (side p)) := side_local p
  intro h
  have eq := select_beam hn p p
  rw [h, map_zero, Pi.zero_apply, ite_eq_left rfl] at eq
  exact zero_ne_one eq

private theorem beam_injective (hn : n ≠ 0) : Function.Injective (beam hn) := by
  intro p q h
  have : IsLocalRing (ZMod (side p)) := side_local p
  by_contra hpq
  have eq := select_beam hn p p
  rw [h, select_beam, ite_eq_right hpq, ite_eq_left rfl] at eq
  exact zero_ne_one eq

private theorem beam_eq_iff (hn : n ≠ 0) (p : Factors n) (x y : ZMod n) :
    beam hn p * x = beam hn p * y ↔ splitClock hn x p = splitClock hn y p := by
  rw [← (splitClock hn).injective.eq_iff, map_mul, map_mul]
  constructor
  · intro h
    simpa [select_beam] using congrFun h p
  · intro h
    funext q
    rw [Pi.mul_apply, Pi.mul_apply, select_beam]
    by_cases hq : q = p
    · subst q
      rw [h]
    · rw [ite_eq_right hq, zero_mul, zero_mul]

private theorem beam_mul (hn : n ≠ 0) (p : Factors n) {e : ZMod n}
    (h : splitClock hn e p = 1) : beam hn p * e = beam hn p := by
  have eq := (beam_eq_iff hn p e 1).mpr (by rw [h, map_one, Pi.one_apply])
  exact eq.trans (mul_one _)

private theorem beam_idempotent (hn : n ≠ 0) (p : Factors n) :
    beam hn p * beam hn p = beam hn p :=
  beam_mul hn p (by rw [select_beam, ite_eq_left rfl])

/-- R14. Minimalne niezerowe idempotenty cyklu to dokładnie selektory
pojedynczych pełnych potęg pierwszych. -/
theorem primary_iff (hn : n ≠ 0) (e : ZMod n) :
    Primary e ↔ ∃ p : Factors n, beam hn p = e := by
  constructor
  · rintro ⟨hne, idem, minimal⟩
    by_contra absent
    apply hne
    apply (splitClock hn).injective
    funext p
    rw [map_zero, Pi.zero_apply]
    apply (bit hn idem p).resolve_right
    intro hp
    have le := beam_mul hn p hp
    exact absent ⟨p, (minimal _ (beam_idempotent hn p) le).resolve_left (beam_ne_zero hn p)⟩
  · rintro ⟨p, rfl⟩
    refine ⟨beam_ne_zero hn p, beam_idempotent hn p, ?_⟩
    intro f hf hle
    rw [mul_comm] at hle
    rcases bit hn hf p with h | h
    · left
      have eq := (beam_eq_iff hn p f 0).mpr (by rw [h, map_zero, Pi.zero_apply])
      exact hle.symm.trans (eq.trans (mul_zero _))
    · exact Or.inr (hle.symm.trans (beam_mul hn p h))

/-- R14. Autonomiczna etykieta jest niepodzielna wtedy i tylko wtedy,
gdy reprezentuje ją dokładnie jeden z kanonicznych idempotentów CRT. -/
theorem forced_axis (hn : n ≠ 0) {a : ZMod n → A} {b : ZMod n → B} (s : Split a b) :
    Indivisible a ↔ ∃! p : Factors n, Represents a (beam hn p) := by
  obtain ⟨e, he, unique⟩ := split_idempotent hn s
  rw [indivisible_iff_primary hn he, primary_iff hn]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, by simpa only [hp] using he, ?_⟩
    exact fun q hq => beam_injective hn ((unique _ hq).trans hp.symm)
  · rintro ⟨p, hp, _⟩
    exact ⟨p, unique _ hp⟩

variable {ι : Type} {Y : ι → Type}

/-- R14. Pełny rozkład wymaga przewidywalności, jednoczesnej realizowalności
wszystkich kombinacji osiąganych wartości, odtwarzania chwili i niepodzielności.
Definicja nie zakłada skończoności zbioru indeksów ani zadanych długości. -/
structure Complete (a : ∀ i, ZMod n → Y i) : Prop where
  local' : ∀ i, Predictable (a i)
  free : ∀ f : ι → ZMod n, ∃ t, ∀ i, a i t = a i (f i)
  exact' : ∀ x y, (∀ i, a i x = a i y) → x = y
  atomic : ∀ i, Indivisible (a i)

variable {a : ∀ i, ZMod n → Y i}

private def others (a : ∀ i, ZMod n → Y i) (i : ι) (x : ZMod n)
    (j : {j // j ≠ i}) : Y j.val := a j.val x

private theorem single (c : Complete a) (i : ι) : Split (a i) (others a i) := by
  classical
  refine ⟨c.local' i, ?_, ?_, ?_⟩
  · intro x y h
    exact funext fun j => c.local' j.val x y (congrFun h j)
  · intro x y
    obtain ⟨t, ht⟩ := c.free (fun j => if j = i then x else y)
    refine ⟨t, by simpa using ht i, ?_⟩
    funext j
    simpa [others, j.property] using ht j.val
  · intro x y h g
    apply c.exact'
    intro j
    by_cases hj : j = i
    · subst j
      exact h
    · exact congrFun g ⟨j, hj⟩

private theorem complete_of_encoding (hn : n ≠ 0) (e : ι ≃ Factors n)
    (rep : ∀ i, Represents (a i) (beam hn (e i))) : Complete a := by
  have coord (i) (x y) : a i x = a i y ↔ splitClock hn x (e i) = splitClock hn y (e i) :=
    ((rep i).2 x y).trans (beam_eq_iff hn (e i) x y)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x y h
    apply (coord i _ _).mpr
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, (coord i x y).mp h]
  · intro f
    refine ⟨(splitClock hn).symm (fun p => splitClock hn (f (e.symm p)) p), ?_⟩
    intro i
    rw [coord, RingEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  · intro x y h
    apply (splitClock hn).injective
    funext p
    obtain ⟨i, rfl⟩ := e.surjective p
    exact (coord i x y).mp (h i)
  · intro i
    exact (indivisible_iff_primary hn (rep i)).mpr ((primary_iff hn _).mpr ⟨e i, rfl⟩)

/-- R14. Klasyfikacja w obu kierunkach. Rodzina jest pełna dokładnie wtedy,
gdy jej relacje równości pochodzą z jednoznacznego przypisania wszystkich
czynników pierwszych do kanałów. -/
theorem complete_iff (hn : n ≠ 0) :
    Complete a ↔ ∃! e : ι ≃ Factors n, ∀ i, Represents (a i) (beam hn (e i)) := by
  classical
  constructor
  · intro c
    have forced (i) := (forced_axis hn (single c i)).mp (c.atomic i)
    let p (i) := (forced i).exists.choose
    have rep (i) : Represents (a i) (beam hn (p i)) := (forced i).exists.choose_spec
    -- Niezależne ustawienie i oraz j wyklucza zduplikowanie składowej.
    have inj : Function.Injective p := by
      intro i j h
      by_contra hij
      obtain ⟨x, y, hxy⟩ := (c.atomic i).1
      obtain ⟨t, ht⟩ := c.free (fun k => if k = i then x else y)
      have hi : a i t = a i x := by simpa using ht i
      have hj : a j t = a j y := by simpa [Ne.symm hij] using ht j
      apply hxy
      refine hi.symm.trans (((rep i).2 t y).mpr ?_)
      rw [h]
      exact ((rep j).2 t y).mp hj
    -- Nieodczytywany selektor wyglądałby tak samo jak chwila 0.
    have surj : Function.Surjective p := by
      intro q
      by_contra absent
      apply beam_ne_zero hn q
      apply c.exact'
      intro i
      have h : p i ≠ q := fun eq => absent ⟨i, eq⟩
      rw [(rep i).2, beam_eq_iff, select_beam, ite_eq_right h, map_zero, Pi.zero_apply]
    refine ⟨Equiv.ofBijective p ⟨inj, surj⟩, rep, ?_⟩
    intro e he
    exact Equiv.ext fun i => (forced i).unique (he i) (rep i)
  · rintro ⟨e, he, _⟩
    exact complete_of_encoding hn e he

/-- R14. Odzyskana z obserwacji bijekcja indeksów z dzielnikami pierwszymi. -/
noncomputable def labelingEquiv (hn : n ≠ 0) (c : Complete a) : ι ≃ Factors n :=
  ((complete_iff hn).mp c).exists.choose

/-- R14. Projekcja każdej etykiety jest dokładnie odpowiadającym jej selektorem CRT. -/
theorem encoding (hn : n ≠ 0) (c : Complete a) (i : ι) :
    Represents (a i) (beam hn (labelingEquiv hn c i)) :=
  ((complete_iff hn).mp c).exists.choose_spec i

private theorem coordinate (hn : n ≠ 0) (c : Complete a) (i : ι) (x y : ZMod n) :
    a i x = a i y ↔
      splitClock hn x (labelingEquiv hn c i) = splitClock hn y (labelingEquiv hn c i) :=
  ((encoding hn c i).2 x y).trans (beam_eq_iff hn _ x y)

/-- R14, R22. Przesunięcie pomnożone przez idempotent przesuwa tylko wskazany
odczyt. W szczególności oba zwroty kroku można badać przy ustalonych pozostałych
etykietach, podstawiając `t = 1` i `t = -1`. -/
theorem isolated_step (hn : n ≠ 0) (c : Complete a) (i : ι) (x t : ZMod n) :
    let y := x + beam hn (labelingEquiv hn c i) * t
    a i y = a i (x + t) ∧ ∀ j, j ≠ i → a j y = a j x := by
  dsimp only
  constructor
  · rw [coordinate hn c, map_add, map_add, map_mul, Pi.add_apply, Pi.add_apply,
      Pi.mul_apply, select_beam, ite_eq_left rfl, one_mul]
  · intro j h
    have ne := (labelingEquiv hn c).injective.ne h
    rw [coordinate hn c, map_add, map_mul, Pi.add_apply, Pi.mul_apply, select_beam,
      ite_eq_right ne, zero_mul, add_zero]

/-- R14. Odczyty są równe dokładnie dla chwil przystających modulo pełną potęgę
przypisanej liczby pierwszej, również po wielokrotnym obiegu całego cyklu. -/
theorem length_forced (hn : n ≠ 0) (c : Complete a) (i : ι) (x y : ℕ) :
    a i (x : ZMod n) = a i (y : ZMod n) ↔ x ≡ y [MOD side (labelingEquiv hn c i)] := by
  rw [coordinate hn c, map_natCast, map_natCast, Pi.natCast_apply, Pi.natCast_apply,
    ZMod.natCast_eq_natCast_iff]

/-- R14. Zbiór przesunięć zachowujących odczyt dowolnej chwili to dokładnie
wielokrotności długości kanału. -/
theorem period_iff (hn : n ≠ 0) (c : Complete a) (i : ι) (k : ℕ) :
    (∀ x, a i (x + (k : ZMod n)) = a i x) ↔ side (labelingEquiv hn c i) ∣ k := by
  constructor
  · intro h
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [zero_add, map_natCast, Pi.natCast_apply, map_zero, Pi.zero_apply] using
      (coordinate hn c i _ _).mp (h 0)
  · intro h x
    rw [coordinate hn c, map_add, Pi.add_apply, map_natCast, Pi.natCast_apply,
      (ZMod.natCast_eq_zero_iff _ _).mpr h, add_zero]

/-- R14. Liczba kanałów pełnej rodziny jest liczbą różnych czynników pierwszych
okresu. Wynik dotyczy indeksów etykiet i nie wyznacza wymiaru przestrzeni. -/
theorem axes_forced (hn : n ≠ 0) (c : Complete a) [Fintype ι] :
    Fintype.card ι = n.primeFactors.card := by
  rw [Fintype.card_congr (labelingEquiv hn c), Fintype.card_coe]

/-- R14. Dwa różne kanały pełnej rodziny mają różne długości. -/
theorem no_equal_lengths (hn : n ≠ 0) (c : Complete a) :
    Function.Injective (fun i => side (labelingEquiv hn c i)) :=
  side_injective.comp (labelingEquiv hn c).injective

/-- R14. Kanoniczna rodzina niezależnych etykiet istnieje dla każdego dodatniego
okresu, włącznie z pustą rodziną przy okresie 1. -/
theorem exists_complete (hn : n ≠ 0) :
    Complete (Y := fun _ : Factors n => ZMod n) (fun p x => beam hn p * x) :=
  complete_of_encoding hn (Equiv.refl _) fun p => ⟨beam_idempotent hn p, fun _ _ => Iff.rfl⟩

/-- R14. Liczba faktycznie osiąganych wartości pojedynczej etykiety jest
dokładnie pełną potęgą pierwszą, nawet gdy typ wartości jest nieskończony. -/
theorem range_card (hn : n ≠ 0) (c : Complete a) (i : ι) :
    Nat.card (Set.range (a i)) = side (labelingEquiv hn c i) := by
  let p := labelingEquiv hn c i
  have : NeZero n := ⟨hn⟩
  have : NeZero (side p) :=
    ⟨(lt_of_lt_of_le (Nat.pos_of_mem_primeFactors p.property) (side_ge_prime p)).ne'⟩
  let g : ZMod (side p) → Set.range (a i) :=
    fun x => ⟨a i (x.val : ZMod n), _, rfl⟩
  have inj : Function.Injective g := by
    intro x y h
    have eq := (length_forced hn c i x.val y.val).mp (congrArg Subtype.val h)
    have hxy := (ZMod.natCast_eq_natCast_iff x.val y.val (side p)).mpr eq
    simpa only [ZMod.natCast_zmod_val] using hxy
  have surj : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
    refine ⟨k, Subtype.ext ((length_forced hn c i _ k).mpr ?_)⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ (side p)).mp (ZMod.natCast_zmod_val _)
  exact (Nat.card_congr (Equiv.ofBijective g ⟨inj, surj⟩)).symm.trans (Nat.card_zmod _)

/-- R14. Odczytane liczności obrazów dają wszystkie długości CRT,
niezależnie od kolejności etykiet i wyboru ich nazw. -/
theorem observed_lengths (hn : n ≠ 0) (c : Complete a) [Fintype ι] :
    Finset.univ.image (fun i => Nat.card (Set.range (a i))) = Finset.univ.image (@side n) := by
  ext l
  simp only [Finset.mem_image, Finset.mem_univ, true_and, range_card hn c]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨labelingEquiv hn c i, h⟩
  · rintro ⟨p, h⟩
    obtain ⟨i, rfl⟩ := (labelingEquiv hn c).surjective p
    exact ⟨i, h⟩

/-- R14. Iloczyn wymuszonych długości pełnej rodziny jest równy okresowi cyklu. -/
theorem product_lengths (hn : n ≠ 0) (c : Complete a) [Fintype ι] :
    ∏ i, side (labelingEquiv hn c i) = n :=
  ((labelingEquiv hn c).prod_comp side).trans
    (Nat.prod_primeFactors_coe_pow_factorization hn).symm

/-- R22. Odczyt odróżnia przeciwne zwroty pojedynczego kroku w każdej chwili. -/
def Oriented (b : ZMod n → A) : Prop :=
  ∀ x, b (x + 1) ≠ b (x - 1)

/-- R22. Etykieta rozróżnia przeciwne zwroty dokładnie wtedy, gdy długość kanału
przekracza 2. Wystarczy porównać sąsiadów jednej chwili. -/
theorem oriented_iff (hn : n ≠ 0) (c : Complete a) (i : ι) :
    Oriented (a i) ↔ 2 < side (labelingEquiv hn c i) := by
  have step (x : ZMod n) : a i (x + 1) ≠ a i (x - 1) ↔ 2 < side (labelingEquiv hn c i) := by
    rw [ne_eq, coordinate hn c, map_add, map_sub, map_one, Pi.add_apply, Pi.sub_apply,
      Pi.one_apply, sub_eq_add_neg, add_right_inj, eq_comm, ZMod.neg_one_eq_one_iff]
    have h := (Nat.prime_of_mem_primeFactors (labelingEquiv hn c i).property).two_le.trans
      (side_ge_prime (labelingEquiv hn c i))
    omega
  exact ⟨fun h => (step 0).mp (h 0), fun h x => (step x).mpr h⟩

private theorem ordered_product (s : Finset ℕ) (h : s.card = 3) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x < y ∧ y < z ∧ ∏ v ∈ s, v = x * y * z := by
  let e := s.orderIsoOfFin h
  have hp := e.toEquiv.prod_comp (fun i : s => i.val)
  rw [Fin.prod_univ_three] at hp
  refine ⟨_, (e 0).property, _, (e 1).property, _, (e 2).property,
    e.strictMono (by decide : (0 : Fin 3) < 1), e.strictMono (by decide : (1 : Fin 3) < 2), ?_⟩
  exact (Finset.prod_coe_sort s (fun v => v)).symm.trans hp.symm

/-- R22. Trzy różne długości większe od dwóch mają iloczyn co najmniej
`3 * 4 * 5`. W tym kroku wystarcza ich różność, bez dodatkowego założenia o podstawach. -/
theorem oriented_product_minimum (s : Finset ℕ) (hc : s.card = 3)
    (h : ∀ l ∈ s, 2 < l) : 60 ≤ ∏ l ∈ s, l := by
  obtain ⟨x, hx, y, _, z, _, hxy, hyz, eq⟩ := ordered_product s hc
  rw [eq]
  have low : 3 ≤ x := h x hx
  exact Nat.mul_le_mul (Nat.mul_le_mul low (by omega : 4 ≤ y)) (by omega : 5 ≤ z)

/-- R22. Dla dowolnych typów wartości trzy kompletne, zorientowane kanały
wymuszają co najmniej 60 chwil. Założenia dotyczą wyłącznie odczytów cyklu. -/
theorem shortest_oriented (hn : n ≠ 0) (c : Complete a) [Fintype ι]
    (three : Fintype.card ι = 3) (orient : ∀ i, Oriented (a i)) : 60 ≤ n := by
  let l (i) := side (labelingEquiv hn c i)
  have inj : Function.Injective l := no_equal_lengths hn c
  have card : (Finset.univ.image l).card = 3 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, three]
  have h : ∀ v ∈ Finset.univ.image l, 2 < v := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (oriented_iff hn c i).mp (orient i)
  have bound := oriented_product_minimum _ card h
  rw [Finset.prod_image inj.injOn] at bound
  exact bound.trans (product_lengths hn c).le

/-- R22. Bez wymogu rozróżniania zwrotów trzy kanały wymuszają co najmniej
30 chwil, ponieważ trzy różne liczby pierwsze mają iloczyn co najmniej 30. -/
theorem shortest (hn : n ≠ 0) (c : Complete a) [Fintype ι]
    (three : Fintype.card ι = 3) : 30 ≤ n := by
  have card := (axes_forced hn c).symm.trans three
  obtain ⟨x, hx, y, _, z, hz, hxy, hyz, eq⟩ := ordered_product n.primeFactors card
  have low := (Nat.prime_of_mem_primeFactors hx).two_le
  have ne : z ≠ 4 := by
    intro h
    exact (by decide : ¬ Nat.Prime 4) (h ▸ Nat.prime_of_mem_primeFactors hz)
  have bound : 30 ≤ x * y * z :=
    Nat.mul_le_mul (Nat.mul_le_mul low (by omega : 3 ≤ y)) (by omega : 5 ≤ z)
  rw [← eq] at bound
  exact bound.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

/-- R22. Pełny rozkład rozróżnia oba zwroty na każdym kanale dokładnie wtedy,
gdy parzysty okres ma czynnik 4. Dla okresu nieparzystego warunek jest automatyczny. -/
theorem all_oriented_iff (hn : n ≠ 0) (c : Complete a) :
    (∀ i, Oriented (a i)) ↔ (2 ∣ n → 4 ∣ n) := by
  constructor
  · intro h h2
    let p : Factors n := ⟨2, Nat.prime_two.mem_primeFactors h2 hn⟩
    obtain ⟨i, hi⟩ := (labelingEquiv hn c).surjective p
    have low := (oriented_iff hn c i).mp (h i)
    rw [hi] at low
    change 2 ^ 1 < 2 ^ n.factorization 2 at low
    have exp := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp low
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn).mpr exp
  · intro h i
    apply (oriented_iff hn c i).mpr
    let p := labelingEquiv hn c i
    by_cases h2 : p.val = 2
    · have hd : 2 ∣ n := h2 ▸ Nat.dvd_of_mem_primeFactors p.property
      have exp := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn).mp (h hd)
      change 2 < p.val ^ n.factorization p.val
      rw [h2]
      exact lt_of_lt_of_le (by decide : 2 < (2 : ℕ) ^ 2) (Nat.pow_le_pow_right (by decide) exp)
    · have hp := (Nat.prime_of_mem_primeFactors p.property).two_le
      exact lt_of_lt_of_le (lt_of_le_of_ne hp (Ne.symm h2)) (side_ge_prime p)

private theorem three_complete (hn : n ≠ 0) (card : n.primeFactors.card = 3) :
    ∃ b : Fin 3 → ZMod n → ZMod n, Complete b := by
  have hc : Fintype.card (Factors n) = 3 := (Fintype.card_coe _).trans card
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun i x => beam hn (e i) * x,
    complete_of_encoding hn e fun i => ⟨beam_idempotent hn (e i), fun _ _ => Iff.rfl⟩⟩

/-- R22. Istnienie trzech niezależnych odczytów z odróżnialnymi zwrotami.
Jako nazwy wartości wystarczają elementy samego cyklu. -/
def ThreeOriented (n : ℕ) : Prop :=
  ∃ b : Fin 3 → ZMod n → ZMod n, Complete b ∧ ∀ i, Oriented (b i)

/-- R22. Pełna charakterystyka arytmetyczna istnienia trzech zorientowanych
kanałów. Typy wartości w świadku nie wymagają dodatkowych struktur. -/
theorem three_oriented_iff (hn : n ≠ 0) :
    ThreeOriented n ↔ n.primeFactors.card = 3 ∧ (2 ∣ n → 4 ∣ n) := by
  constructor
  · rintro ⟨b, c, h⟩
    exact ⟨(axes_forced hn c).symm.trans (Fintype.card_fin 3), (all_oriented_iff hn c).mp h⟩
  · rintro ⟨hc, h⟩
    obtain ⟨b, c⟩ := three_complete hn hc
    exact ⟨b, c, (all_oriented_iff hn c).mpr h⟩

/-- R22. Świadek złożony z trzech niezależnych etykiet na cyklu 60.
Zbiór liczności obrazów tych etykiet jest równy `{3, 4, 5}`. -/
theorem oriented_sixty :
    ∃ b : Fin 3 → ZMod 60 → ZMod 60, Complete b ∧ (∀ i, Oriented (b i)) ∧
      Finset.univ.image (fun i => Nat.card (Set.range (b i))) = {3, 4, 5} := by
  obtain ⟨b, c, h⟩ := (three_oriented_iff (by decide : (60 : ℕ) ≠ 0)).mpr (by decide +kernel)
  refine ⟨b, c, h, ?_⟩
  rw [observed_lengths (by decide) c]
  decide +kernel

/-- R22. Okres 60 jest osiąganym minimum dla trzech zorientowanych kanałów. -/
theorem oriented_minimum : IsLeast {k : ℕ | k ≠ 0 ∧ ThreeOriented k} 60 := by
  obtain ⟨b, c, h, _⟩ := oriented_sixty
  refine ⟨⟨by decide, b, c, h⟩, ?_⟩
  rintro k ⟨hk, b, c, h⟩
  exact shortest_oriented hk c (Fintype.card_fin 3) h

/-- R22. Pominięcie rozróżnialności zwrotów zmienia osiągane minimum na 30. -/
theorem unoriented_minimum :
    IsLeast {k : ℕ | k ≠ 0 ∧ ∃ b : Fin 3 → ZMod k → ZMod k, Complete b} 30 := by
  refine ⟨⟨by decide, three_complete (by decide) (by decide +kernel)⟩, ?_⟩
  rintro k ⟨hk, b, c⟩
  exact shortest hk c (Fintype.card_fin 3)

/-- R30, R81. Jeżeli okres jest wielokrotnością 12 i ma co najmniej trzy różne
czynniki pierwsze, to jeden z nich ma wartość co najmniej 5 i jego iloczyn z 12
dzieli okres. Nie ustalamy z góry wartości tego czynnika. -/
theorem third_prime (h12 : 12 ∣ n) (three : 3 ≤ n.primeFactors.card) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ 12 * p ∣ n := by
  have outside : ¬ n.primeFactors ⊆ (12 : ℕ).primeFactors := by
    intro h
    have le := Finset.card_le_card h
    have small : (12 : ℕ).primeFactors.card = 2 := by decide +kernel
    omega
  obtain ⟨p, hp, hnot⟩ := Finset.not_subset.mp outside
  have pp := Nat.prime_of_mem_primeFactors hp
  have nd : ¬ p ∣ 12 := fun h => hnot (pp.mem_primeFactors h (by decide))
  have large : 5 ≤ p := by
    have small : ∀ i : Fin 5, i.val ≠ 0 → i.val ∣ 12 := by decide
    exact le_of_not_gt fun h => nd (small ⟨p, h⟩ pp.ne_zero)
  have cop := (pp.coprime_iff_not_dvd.mpr nd).symm
  exact ⟨p, pp, large, cop.mul_dvd_of_dvd_of_dvd h12 (Nat.dvd_of_mem_primeFactors hp)⟩

/-- R30, R81. Dodatnia wielokrotność 12 o co najmniej trzech różnych
czynnikach pierwszych ma wartość co najmniej 60. Nie zakładamy `5 ∣ n`. -/
theorem first_three (hn : 0 < n) (h12 : 12 ∣ n) (three : 3 ≤ n.primeFactors.card) :
    60 ≤ n := by
  obtain ⟨p, _, hp, hd⟩ := third_prime h12 three
  exact (Nat.mul_le_mul_left 12 hp).trans (Nat.le_of_dvd hn hd)

/-- R14, R30, R81. Gdy rzędy wymusiły czynnik 12, trzy etykiety dają
dolną granicę 60, a rozróżnianie zwrotów wynika już z podzielności przez 4. -/
theorem first_three_labels (hn : 0 < n) (h12 : 12 ∣ n) (c : Complete a) [Fintype ι]
    (three : Fintype.card ι = 3) : 60 ≤ n ∧ ∀ i, Oriented (a i) := by
  have hc := (axes_forced hn.ne' c).symm.trans three
  exact ⟨first_three hn h12 hc.ge,
    (all_oriented_iff hn.ne' c).mpr fun _ => dvd_trans (by decide : 4 ∣ 12) h12⟩

/-- R30, R81. Świadek arytmetyczny dla `d = 5` i krótszych odstępów `p = 20`,
`q = 15`. Oba ilorazy przez NWD są rzędami odpowiednich potęg generatora. -/
theorem sixty_witness :
    (60 : ℕ).primeFactors.card = 3 ∧ 0 < (60 : ℕ) ∧ 12 ∣ 60 ∧ 5 ∣ 60 ∧
    60 = 12 * 5 ∧ Odd (5 : ℕ) ∧ 20 = 4 * 5 ∧ 15 = 3 * 5 ∧
    Even (20 : ℕ) ∧ Odd (15 : ℕ) ∧ 2 * 20 ≤ 60 ∧ 2 * 15 ≤ 60 ∧
    60 / Nat.gcd 60 20 = 3 ∧ 60 / Nat.gcd 60 15 = 4 ∧ (60 : ℕ).primeFactors = {2, 3, 5} := by
  decide +kernel

/-- R30, R81. W klasie dodatnich wielokrotności 12 o dokładnie trzech
czynnikach pierwszych okres 60 jest osiąganym minimum. -/
theorem first_three_minimum :
    IsLeast {k : ℕ | 0 < k ∧ 12 ∣ k ∧ k.primeFactors.card = 3} 60 := by
  refine ⟨⟨by decide, by decide, sixty_witness.1⟩, ?_⟩
  rintro k ⟨hk, h12, hc⟩
  exact first_three hk h12 hc.ge

/-- R30, R81. Okres 84 spełnia warunki trzech kanałów i ma postać `12 * d`
z nieparzystym `d`, a mimo to nie dzieli się przez 5 ani przez 60. -/
theorem eighty_four :
    0 < (84 : ℕ) ∧ 12 ∣ 84 ∧ (84 : ℕ).primeFactors.card = 3 ∧ ¬ 5 ∣ 84 ∧ ¬ 60 ∣ 84 ∧
    84 = 12 * 7 ∧ Odd (7 : ℕ) ∧ (84 : ℕ).primeFactors = {2, 3, 7} ∧ ThreeOriented 84 := by
  rw [three_oriented_iff (by decide)]
  decide +kernel

/-- R22, R30, R81. Nieparzysty okres 105 realizuje trzy zorientowane kanały
i dzieli się przez 5, lecz nie jest wielokrotnością 12 ani 60. -/
theorem one_hundred_five :
    105 = 3 * 5 * 7 ∧ (105 : ℕ).primeFactors = {3, 5, 7} ∧
    (105 : ℕ).primeFactors.card = 3 ∧ 5 ∣ 105 ∧ ¬ 12 ∣ 105 ∧ ¬ 60 ∣ 105 ∧
    ThreeOriented 105 := by
  rw [three_oriented_iff (by decide)]
  decide +kernel

end SeedCore.L1_GeometricExtremaToClock.Channels

set_option maxHeartbeats 1300000
noncomputable section

namespace SeedCore.L1_GeometricExtremaToClock
open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry SeedCore.L1_Clock12_60
open Real

private theorem rot_exp (a : ℝ) : rot a = Complex.exp (a * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold rot
  ring

private theorem unit_turn (w : ℝ) (k : ℕ) :
    (phaseStep w)^k = rot (2*(k*w)) := by
  rw [phaseStep,rot_exp,rot_exp,←Complex.exp_natCast_mul,←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- R29, R82. Rząd kroku uzyskanego z próbkowania π/n, dla n dodatniego. -/
theorem sampled_order {n : ℕ} (h : n ≠ 0) : orderOf (phaseStep (π/n)) = n := by
  have e : phaseStep (π/n) = Complex.exp (2 * ↑Real.pi * Complex.I / n) := by
    rw [phaseStep, rot_exp, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e]
  exact (Complex.isPrimitiveRoot_exp n h).eq_orderOf.symm

private theorem even_jump (w : ℝ) (k : ℕ) :
    (F w)^[2*k] = Q ((↑(2*k:ℕ):ℝ)*w) := by
  have he : (F w)^[2] = Q (2*w) := funext (F_twice w)
  rw [Function.iterate_mul,he]
  funext u
  rw [iterate_Q]
  push_cast
  ring_nf

private theorem odd_jump (w : ℝ) (k : ℕ) :
    (F w)^[2*k+1] = F ((↑(2*k+1:ℕ):ℝ)*w) := by
  funext u
  rw [Function.iterate_succ_apply',even_jump,F,J_commutes,Q_add,F]
  push_cast
  ring_nf

private theorem clock_distance (u : SeedPair) (hu : normSq u=1) (w : ℝ) :
    ‖blochC u - rot w ^ 2 * blochC u‖^2 = 4*(1-blochX u^2)*sin w^2 := by
  have c := bloch_radius_identity u
  rw [hu] at c
  have e : 1 - rot w ^ 2 = -2 * Complex.I * (sin w:ℂ) * rot w := by
    have trig : (cos w:ℂ)^2 + (sin w:ℂ)^2 = 1 := by exact_mod_cast cos_sq_add_sin_sq w
    unfold rot
    linear_combination (sin w:ℂ)^2 * Complex.I_sq - trig
  have hz : ‖rot w‖ = 1 := by rw [rot_exp,Complex.norm_exp_ofReal_mul_I]
  rw [← show (1 - rot w ^ 2) * blochC u =
    blochC u - rot w ^ 2 * blochC u by ring,e]
  simp only [norm_mul, norm_neg, Complex.norm_two, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, hz, mul_pow, sq_abs]
  linear_combination 4*sin w^2 * c

private theorem angle_cost (u : SeedPair) (hu : normSq u=1) (w : ℝ) :
    scalarInterval u (Q w u) = 4*(1-blochX u^2)*sin w^2 := by
  have h := chord_interval u (Q w u)
  rw [chordSq,Q_fixes_blochX,Q_advances_blochC,Q_preserves_normSq,clock_distance u hu] at h
  linarith

private theorem interval_correction (u : SeedPair) (w : ℝ) :
    scalarInterval u (F w u) = scalarInterval u (Q w u) + 4*blochX u^2 := by
  have h := chord_interval u (Q w u)
  have f := chord_interval u (F w u)
  rw [chordSq,Q_fixes_blochX,Q_advances_blochC,Q_preserves_normSq] at h
  rw [chordSq,F_negates_blochX,F_advances_blochC,F_preserves_normSq] at f
  linarith

def dotB (u v : SeedPair) : ℝ :=
  let a := direction u
  let b := direction v
  a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

private theorem step_dot (w : ℝ) (u : SeedPair) (hn : normSq u = 1) :
    dotB u (Q w u) = 1 - 2*(sin w)^2*(1-blochX u^2) := by
  have h := chord_interval u (Q w u)
  rw [chordSq,Q_preserves_normSq,angle_cost u hn] at h
  have h1 := bloch_radius_identity u
  have h2 := bloch_radius_identity (Q w u)
  rw [Q_preserves_normSq,hn] at h2
  rw [hn] at h1
  simp only [dotB,direction,← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im] at h h1 h2 ⊢
  linarith

private def move (e c s : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (e*p.1, c*p.2.1+s*p.2.2, c*p.2.2-s*p.2.1)

private theorem move_F (w : ℝ) (u : SeedPair) :
    direction (F w u) = move (-1) (cos (2*w)) (sin (2*w)) (direction u) := by
  simp only [direction,F_negates_blochX,F_advances_blochC,move,rot,pow_two,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Real.cos_two_mul',Real.sin_two_mul]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

private theorem move_Q (w : ℝ) (u : SeedPair) :
    direction (Q w u) = move 1 (cos (2*w)) (sin (2*w)) (direction u) := by
  simp only [direction,Q_fixes_blochX,Q_advances_blochC,move,rot,pow_two,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Real.cos_two_mul',Real.sin_two_mul]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

private theorem signed_volume (c s : ℝ) (p : ℝ × ℝ × ℝ) (h : c^2+s^2 = 1) :
    let g := move (-1) c s
    volume p (g p) (g (g p)) (g (g (g p))) = 8*s^3*p.1*(p.2.1^2+p.2.2^2) := by
  calc
    _ = 2*s*p.1*(p.2.1^2+p.2.2^2)*((c^2+s^2+1)^2-4*c^2) := by
      simp only [volume,move]
      ring
    _ = _ := by
      rw [h]
      linear_combination -8*s*p.1*(p.2.1^2+p.2.2^2) * h

private theorem rank_formula (w : ℝ) (u : SeedPair) :
    test (F w) u = 8*(sin (2*w))^3*blochX u*((blochC u).im^2+(blochC u).re^2) := by
  simp only [test,move_F]
  exact signed_volume _ _ _ (cos_sq_add_sin_sq _)

private theorem original_zero (w : ℝ) (u : SeedPair) : test (Q w) u = 0 := by
  simp only [test,volume,direction,Q_fixes_blochX]
  ring

private theorem step_triangle (e c s : ℝ) (p : ℝ × ℝ × ℝ)
    (h : c^2+s^2 = 1) (he : e^2 = 1) :
    det3 p (move e c s p) (move e c s (move e c s p)) =
      2*s*(e*c-1)*p.1*(p.2.1^2+p.2.2^2) := by
  simp only [det3,move]
  linear_combination (-s*p.1*(p.2.1^2+p.2.2^2))*(h + he)

private theorem loop_formula (u : SeedPair) (hn : normSq u=1) (w : ℝ) :
    (readTriple (Q w) u).im = -2 * blochX u * (1-(blochX u)^2) * cos w * (sin w)^3 := by
  have he : (blochC u).im^2+(blochC u).re^2 = 1-blochX u^2 := by
    have h := bloch_radius_identity u
    rw [hn,←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h
    linarith
  have ht := triple_volume u (Q w u) (Q w (Q w u))
  simp only [move_Q] at ht
  rw [step_triangle _ _ _ _ (cos_sq_add_sin_sq _) (by norm_num),direction] at ht
  dsimp only at ht
  rw [he,sin_two_mul,cos_two_mul_eq_one_sub] at ht
  unfold readTriple
  linear_combination ht/4

private theorem reflected_triangle (u : SeedPair) (hu : normSq u=1) (w : ℝ) :
    (readTriple (F w) u).im = -2 * blochX u * (1-blochX u^2) * sin w * (cos w)^3 := by
  have he : (blochC u).im^2+(blochC u).re^2 = 1-blochX u^2 := by
    have h := bloch_radius_identity u
    rw [hu,←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h
    linarith
  have ht := triple_volume u (F w u) (F w (F w u))
  simp only [move_F] at ht
  rw [step_triangle _ _ _ _ (cos_sq_add_sin_sq _) (by norm_num),direction] at ht
  dsimp only at ht
  rw [he,sin_two_mul,cos_two_mul] at ht
  unfold readTriple
  linear_combination ht/4

private theorem witness : ∃ u : SeedPair, normSq u = 1 ∧ 3*(blochX u)^2 = 1 ∧ 0 < blochX u := by
  let t := Real.arcsin (Real.sqrt (1/3)) / 2
  let u : SeedPair := ((Real.cos t : ℂ),(Real.sin t : ℂ))
  have hs : Real.sin (2*t) = Real.sqrt (1/3) := by
    rw [show 2*t = Real.arcsin (Real.sqrt (1/3)) by unfold t; ring]
    exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg (1/3)]) (by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)])
  have he : blochX u = Real.sin (2*t) := by
    simp only [blochX,u,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,Real.sin_two_mul]
    ring
  refine ⟨u,?_,?_,?_⟩
  · simp only [u,normSq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Real.cos_sq_add_sin_sq _
  · rw [he,hs,Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [he,hs]
    positivity

def frame (u : SeedPair) (w : ℝ) : Prop :=
  let b := Q w u
  let c := Q w b
  dotB u b = 0 ∧ dotB b c = 0 ∧ dotB u c = 0

/-- R24. Trzy osie od środka wymagają t = π/3 i 3X² = 1 dla 0 < t < π/2. -/
theorem frame_iff (u : SeedPair) (hn : normSq u=1) (w : ℝ) (hw : 0 < w) (hm : w < π/2) :
    frame u w ↔ w = π/3 ∧ 3*(blochX u)^2=1 := by
  have hN := (Q_preserves_normSq w u).trans hn
  have hf : blochX (Q w u) = blochX u := Q_fixes_blochX _ _
  have h2 : dotB u (Q w (Q w u)) =
      1 - 2*(sin (2*w))^2*(1-blochX u^2) := by
    rw [Q_add,← two_mul,step_dot _ _ hn]
  unfold frame
  dsimp only
  rw [h2,step_dot _ _ hn,step_dot _ _ hN,hf,Real.sin_two_mul]
  constructor
  · rintro ⟨h,_,j⟩
    have hc : 4*(cos w)^2=1 := by linear_combination 4*(cos w)^2*h - j
    have hp := cos_pos_of_mem_Ioo (x:=w) ⟨by linarith [Real.pi_pos],hm⟩
    have hc' : cos w=1/2 := by nlinarith
    have ha : w = π/3 := by
      exact Real.injOn_cos ⟨hw.le,by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ (hc'.trans Real.cos_pi_div_three.symm)
    have hs : (sin w)^2=3/4 := by nlinarith [Real.sin_sq_add_cos_sq w]
    rw [hs] at h
    exact ⟨ha,by linarith⟩
  · rintro ⟨rfl,hx⟩
    rw [Real.cos_pi_div_three,show (sin (π/3))^2=3/4 by
      nlinarith [Real.sin_sq_add_cos_sq (π/3),Real.cos_pi_div_three]]
    refine ⟨by linarith,by linarith,?_⟩
    rw [show 2*sin (π/3)*(1/2)=sin (π/3) by ring]
    nlinarith [show sin (π/3)^2=3/4 by
      nlinarith [Real.sin_sq_add_cos_sq (π/3),Real.cos_pi_div_three]]

private theorem frame_exists : ∃ u : SeedPair, normSq u=1 ∧ 0 < blochX u ∧ frame u (π/3) := by
  obtain ⟨u,hn,hx,hp⟩ := witness
  exact ⟨u,hn,hp,(frame_iff u hn _ (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).mpr ⟨rfl,hx⟩⟩

private theorem latitude_max (x : ℝ) (hx : x ≤ 1) :
    x*(1-x)^2 ≤ 4/27 ∧ (x*(1-x)^2 = 4/27 ↔ x=1/3) := by
  have h : 4/27 - x*(1-x)^2 = (4/3-x)*(x-1/3)^2 := by ring
  have p : 0 < 4/3-x := by linarith
  constructor
  · exact sub_nonneg.mp (h.symm ▸ mul_nonneg p.le (sq_nonneg _))
  constructor
  · intro eq
    rw [eq,sub_self] at h
    have e := (mul_eq_zero.mp h.symm).resolve_left p.ne'
    nlinarith
  · intro eq; rw [eq];norm_num

private theorem time_max (y : ℝ) (hy : 0 ≤ y) :
    y^3*(1-y) ≤ 27/256 ∧ (y^3*(1-y) = 27/256 ↔ y=3/4) := by
  have h : 27/256-y^3*(1-y) = (y^2+y/2+3/16)*(y-3/4)^2 := by ring
  have p : 0 < y^2+y/2+3/16 := by positivity
  constructor
  · rw [← sub_nonneg,h];exact mul_nonneg p.le (sq_nonneg _)
  constructor
  · intro eq
    rw [eq,sub_self] at h
    have e := (mul_eq_zero.mp h.symm).resolve_left p.ne'
    nlinarith
  · intro eq;rw [eq];norm_num

def strength (x y : ℝ) := 4 * (x*(1-x)^2) * (y^3*(1-y))

private theorem sharp (x y : ℝ) (hx : x≤1) (hy : 0≤y) (hlt : y≤1) :
    strength x y ≤ 1/16 ∧ (strength x y = 1/16 ↔ x=1/3 ∧ y=3/4) := by
  obtain ⟨a,b⟩:=latitude_max x hx
  obtain ⟨c,d⟩:=time_max y hy
  have py : 0 ≤ y^3*(1-y) := mul_nonneg (by positivity) (sub_nonneg.mpr hlt)
  have hy' : strength x y ≤ 4*(4/27)*(y^3*(1-y)) :=
    mul_le_mul_of_nonneg_right (by linarith) py
  have hh : strength x y ≤ 1/16 := by linarith
  refine ⟨hh, ?_⟩
  constructor
  · intro eq
    have ey : y^3*(1-y)=27/256 := by linarith
    unfold strength at eq
    rw [ey] at eq
    exact ⟨b.mp (by linarith),d.mp ey⟩
  · rintro ⟨rfl,rfl⟩;norm_num [strength]

private theorem loop_strength (u : SeedPair) (hn : normSq u=1) (t : ℝ) :
    (readTriple (Q t) u).im^2 = strength ((blochX u)^2) ((Real.sin t)^2) := by
  rw [loop_formula u hn,strength,show 1-(Real.sin t)^2=(Real.cos t)^2 by linarith [Real.sin_sq_add_cos_sq t]]
  ring

/-- R24. Maksimum orientacji pętli na przedziale 0 < t < π/2 jest równoważne ortogonalności ramy. -/
theorem maximal_frame (u : SeedPair) (hn : normSq u=1) (t : ℝ)
    (ht : 0<t) (ht' : t<Real.pi/2) :
    (readTriple (Q t) u).im^2 ≤ 1/16 ∧ ((readTriple (Q t) u).im^2 = 1/16 ↔ frame u t) := by
  rw [loop_strength u hn,frame_iff u hn t ht ht']
  have h := bloch_radius_identity u
  rw [hn] at h
  have hx : (blochX u)^2 ≤ 1 := by nlinarith [sq_nonneg ‖blochC u‖]
  have hs := Real.sin_sq_add_cos_sq t
  obtain ⟨a,b⟩ := sharp _ _ hx (sq_nonneg (Real.sin t)) (by nlinarith)
  rw [b]
  refine ⟨a,?_⟩
  constructor
  · rintro ⟨e,f⟩
    have hp := Real.cos_pos_of_mem_Ioo (x:=t) ⟨by linarith [Real.pi_pos],ht'⟩
    have hc : Real.cos t=1/2 := by nlinarith
    exact ⟨Real.injOn_cos ⟨ht.le,by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
        (hc.trans Real.cos_pi_div_three.symm),by linarith⟩
  · rintro ⟨rfl,hx'⟩
    exact ⟨by linarith, by nlinarith [Real.cos_pi_div_three]⟩

/-- R24. Dokładna realizacja granicy 1/16 w dodatniej półsferze. -/
theorem attainment : ∃ u : SeedPair, normSq u=1 ∧ 0<blochX u ∧ (readTriple (Q (Real.pi/3)) u).im^2=1/16 := by
  obtain ⟨u,h,p,f⟩ := frame_exists
  exact ⟨u,h,p,(maximal_frame u h _ (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).2.mpr f⟩

/-- R26. Ostra granica kwadratu wyznacznika dla jednostkowego stanu. -/
theorem volume_bound (w : ℝ) (u : SeedPair) (hn : normSq u = 1) :
    27 * test (F w) u ^ 2 ≤ 256 := by
  have he : (blochC u).im^2+(blochC u).re^2 = 1-blochX u^2 := by
    have h := bloch_radius_identity u
    rw [hn,← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  have hx : blochX u ^ 2 ≤ 1 := by nlinarith [bloch_radius_identity u, sq_nonneg ‖blochC u‖]
  have ha : Real.sin (2*w) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2*w), sq_nonneg (Real.cos (2*w))]
  have hb : (Real.sin (2*w)^2)^3 ≤ 1 := pow_le_one₀ (sq_nonneg _) ha
  have hl := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1728 * blochX u^2 * (1-blochX u^2)^2 by positivity)
  have hz := mul_nonneg (sq_nonneg (3*blochX u^2-1)) (show 0 ≤ 4-3*blochX u^2 by linarith)
  rw [rank_formula,he]
  linarith

def d2 (a b : (ℝ × ℝ × ℝ)) := (a.1-b.1)^2+(a.2.1-b.2.1)^2+(a.2.2-b.2.2)^2

/-- R26. Każda z sześciu cięciw ma kwadrat 8/3. -/
theorem tetrahedron (u : SeedPair) (hn : normSq u = 1) (hx : 3*(blochX u)^2 = 1) :
    let a := direction u
    let b := direction (F (Real.pi/4) u)
    let c := direction (F (Real.pi/4) (F (Real.pi/4) u))
    let d := direction (F (Real.pi/4) (F (Real.pi/4) (F (Real.pi/4) u)))
    d2 a b = 8/3 ∧ d2 a c = 8/3 ∧ d2 a d = 8/3 ∧ d2 b c = 8/3 ∧
      d2 b d = 8/3 ∧ d2 c d = 8/3 := by
  have h := bloch_radius_identity u
  rw [hn,← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp only [move_F, show 2*(Real.pi/4) = Real.pi/2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp only [direction,move,d2]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

/-- R26. Osiągnięcie kresu wyznacznika przy π/4 i 3X² = 1. -/
theorem volume_attained (u : SeedPair) (hn : normSq u = 1) (hx : 3*(blochX u)^2 = 1) :
    27 * test (F (Real.pi/4)) u ^ 2 = 256 := by
  have he : (blochC u).im^2+(blochC u).re^2 = 2/3 := by
    have h := bloch_radius_identity u
    rw [hn,← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  rw [rank_formula,he,show 2*(Real.pi/4) = Real.pi/2 by ring,Real.sin_pi_div_two]
  nlinarith

private theorem triple_score (u : SeedPair) (hu : normSq u=1) (w : ℝ) (k : ℕ) :
    (readTriple ((F w)^[k]) u).im^2 =
     strength (blochX u ^2) (if Even k then sin (k*w)^2 else cos (k*w)^2) := by
  by_cases e : Even k
  · rw [ite_eq_left e]
    obtain ⟨j,rfl⟩:=e
    rw [←two_mul,even_jump]
    exact loop_strength u hu _
  · rw [ite_eq_right e]
    obtain ⟨j,rfl⟩:=Nat.not_even_iff_odd.mp e
    rw [odd_jump,reflected_triangle u hu,strength]
    rw [show 1-cos ((↑(2*j+1:ℕ):ℝ)*w)^2=sin ((↑(2*j+1:ℕ):ℝ)*w)^2 by
      linarith [sin_sq_add_cos_sq ((↑(2*j+1:ℕ):ℝ)*w)]]
    ring

/-- R79. Maksimum orientacji ustala 3X² = 1. Parzystość odstępu zmienia warunek kątowy. -/
theorem score_bound (u : SeedPair) (hu : normSq u=1) (w : ℝ) (k : ℕ) :
    (readTriple ((F w)^[k]) u).im^2 ≤ 1/16 ∧
    ((readTriple ((F w)^[k]) u).im^2 = 1/16 ↔ 3*blochX u^2=1 ∧
      (if Even k then sin (k*w)^2 else cos (k*w)^2)=3/4) := by
  have h := bloch_radius_identity u
  rw [hu] at h
  have hx : blochX u^2≤1 := by nlinarith [sq_nonneg ‖blochC u‖]
  have hs := sin_sq_add_cos_sq (k*w)
  rw [triple_score u hu]
  obtain ⟨a,b⟩ := sharp _ (if Even k then sin (k*w)^2 else cos (k*w)^2)
    hx (by split <;> positivity) (by split <;> nlinarith [sq_nonneg (sin (k*w)),sq_nonneg (cos (k*w))])
  exact ⟨a,b.trans (and_congr (by constructor <;> intro ha <;> linarith) Iff.rfl)⟩

private theorem volume_stride_bound (u : SeedPair) (hu : normSq u=1) (w : ℝ) (k : ℕ) :
    27*(test ((F w)^[k]) u)^2 ≤ 256 := by
  rcases Nat.even_or_odd k with e|e
  · obtain ⟨j,rfl⟩:=e
    rw [←two_mul,even_jump,original_zero];norm_num
  · obtain ⟨j,rfl⟩:=e
    rw [odd_jump]; exact volume_bound _ u hu

private theorem volume_angle (u : SeedPair) (hu : normSq u=1) (hx : 3*blochX u^2=1) (w : ℝ)
    (h : 27*(test (F w) u)^2 = 256) : (sin w)^2=1/2 := by
  have he : (blochC u).im^2+(blochC u).re^2 = 2/3 := by
    have hr := bloch_radius_identity u
    rw [hu,← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hr
    linarith
  rw [rank_formula,he,mul_pow,mul_pow,mul_pow,show blochX u^2=1/3 by linarith] at h
  have e : (sin (2*w)^2)^3=1 := by
    rw [← pow_mul]
    rw [← pow_mul, Nat.mul_comm 3 2] at h
    linear_combination h/256
  have hh : sin (2*w)^2=1 := by
    have eq : (sin (2*w)^2-1)*((sin (2*w)^2)^2+sin (2*w)^2+1)=0 := by
      linear_combination e
    have hpos : 0 < (sin (2*w)^2)^2+sin (2*w)^2+1 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hpos.ne')
  have hz : cos (2*w)=0 := by nlinarith [sin_sq_add_cos_sq (2*w)]
  rw [cos_two_mul'] at hz
  linarith [sin_sq_add_cos_sq w]

def distF (w : ℝ) (u : SeedPair) (k : ℕ) := scalarInterval u ((F w)^[k] u)

private theorem dist_pair (u : SeedPair) (hu : normSq u=1) (w : ℝ) (k : ℕ) :
    let s := (sin (k*w))^2
    distF w u k = 4*(1-blochX u^2)*s + (if Even k then 0 else 4*blochX u^2) ∧
    distF w u (2*k) = 16*(1-blochX u^2)*s*(1-s) := by
  dsimp only [distF]
  rw [even_jump,angle_cost u hu]
  constructor
  · rcases Nat.even_or_odd k with h|h
    · rw [ite_eq_left h]
      obtain ⟨i,rfl⟩:=h
      rw [←two_mul,even_jump,angle_cost u hu,add_zero]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h)]
      obtain ⟨i,rfl⟩:=h
      rw [odd_jump,interval_correction,angle_cost u hu]
  · push_cast
    rw [mul_assoc (2:ℝ) (k:ℝ) w,Real.sin_two_mul]
    have he := Real.sin_sq_add_cos_sq (k*w)
    linear_combination 16*(1-blochX u^2)*sin (k*w)^2 * he

private theorem frame_constraints (u : SeedPair) (hu : normSq u=1) (w : ℝ) (p : ℕ)
    (a : distF w u p=2) (b : distF w u (2*p)=2) :
    3*blochX u^2=1 ∧ ((Even p ∧ (sin (p*w))^2=3/4) ∨ (Odd p ∧ (sin (p*w))^2=1/4)) := by
  obtain ⟨ha,hb⟩:=dist_pair u hu w p
  rw [a] at ha
  rw [b] at hb
  by_cases e : Even p
  · rw [ite_eq_left e] at ha
    have hs : (sin (p*w))^2=3/4 := by
      linear_combination (hb - 4*(1-(sin (p*w))^2)*ha)/8
    rw [hs] at ha
    exact ⟨by linarith,Or.inl ⟨e,hs⟩⟩
  · rw [ite_eq_right e] at ha
    have hs : (sin (p*w))^2=1/4 := by
      linear_combination (-hb - 4*(sin (p*w))^2*ha)/8
    rw [hs] at ha
    exact ⟨by linarith,Or.inr ⟨Nat.not_even_iff_odd.mp e,hs⟩⟩

private theorem tetra_constraints (u : SeedPair) (hu : normSq u=1) (hx : 3*blochX u^2=1) (w : ℝ) (q : ℕ)
    (a : distF w u q=8/3) (b : distF w u (2*q)=8/3) :
    Odd q ∧ (sin (q*w))^2=1/2 := by
  obtain ⟨ha,hb⟩:=dist_pair u hu w q
  rw [a,show blochX u^2 = 1/3 by linarith] at ha
  by_cases e : Even q
  · rw [ite_eq_left e] at ha
    rw [b,show (sin (q*w))^2=1 by linarith] at hb
    norm_num at hb
  · rw [ite_eq_right e] at ha
    exact ⟨Nat.not_even_iff_odd.mp e,by linarith⟩

private theorem angle_count (n k r : ℕ) (hn : 0<n) (hk : 2*k≤n) (hr : 2≤r)
    (h : sin (k*(π/n))^2=sin (π/r)^2) : n=r*k := by
  have ha : 0<(n:ℝ) := by exact_mod_cast hn
  have hb : 2*(k:ℝ) ≤ n := by exact_mod_cast hk
  have hc : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hd : 0 < (r:ℝ) := by linarith
  have x : (k:ℝ)*(π/n) ∈ Set.Icc (-(π/2)) (π/2) := by
    refine ⟨by linarith [Real.pi_pos,show 0≤(k:ℝ)*(π/n) by positivity],?_⟩
    rw [←mul_div_assoc,div_le_div_iff₀ ha (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_right hb Real.pi_pos.le]
  have y : π/(r:ℝ) ∈ Set.Icc (-(π/2)) (π/2) := by
    refine ⟨by linarith [Real.pi_pos, show 0≤π/(r:ℝ) by positivity],?_⟩
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hc
  have h1 := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0≤(k:ℝ)*(π/n) by positivity) (by linarith [x.2,Real.pi_pos])
  have h2 := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0≤π/(r:ℝ) by positivity) (by linarith [y.2,Real.pi_pos])
  have e : (k:ℝ)*(π/n) = π/(r:ℝ) := Real.injOn_sin x y (by nlinarith)
  rw [←mul_div_assoc] at e
  have ec := (div_eq_div_iff ha.ne' hd.ne').mp e
  have ee : (n:ℝ) = r*(k:ℝ) := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
  exact_mod_cast ee

def fourReadings (n p q : ℕ) (u : SeedPair) : Prop :=
  let w := π/n
  distF w u p = 2 ∧ distF w u (2*p) = 2 ∧
  distF w u q = 8/3 ∧ distF w u (2*q) = 8/3

private theorem necessary (n p q : ℕ) (hn : 0<n) (hp : 2*p≤n) (hq : 2*q≤n)
    (u : SeedPair) (hu : normSq u=1) (read : fourReadings n p q u) :
    3*blochX u^2=1 ∧ ∃ d : ℕ, Odd d ∧ n=12*d ∧ p=4*d ∧ q=3*d := by
  obtain ⟨a,b,c,e⟩:=read
  obtain ⟨hx,ht⟩:=frame_constraints _ hu _ _ a b
  obtain ⟨ho,hs⟩:=tetra_constraints _ hu hx _ _ c e
  have eq : n=4*q := by
    apply angle_count _ _ _ hn hq (by decide)
    rw [hs]
    norm_num
    nlinarith [Real.sin_sq_add_cos_sq (π/4),Real.sin_pi_div_four,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  refine ⟨hx,?_⟩
  rcases ht with ⟨_,h⟩|⟨he,h⟩
  · have ea : n=3*p := by
      apply angle_count _ _ _ hn hp (by decide)
      rw [h]
      norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    obtain ⟨j,hj⟩ := ho
    refine ⟨q/3,⟨q/6,by omega⟩,by omega,by omega,by omega⟩
  · have ea : n=6*p := by
      apply angle_count _ _ _ hn hp (by decide)
      rw [h]
      norm_num [Real.sin_pi_div_six]
    obtain ⟨j,hj⟩:=he
    omega

private theorem sufficient (d : ℕ) (odd : Odd d) (u : SeedPair) (hu : normSq u=1)
    (hx : 3*blochX u^2=1) : fourReadings (12*d) (4*d) (3*d) u := by
  let w := π/((↑(12*d:ℕ)):ℝ)
  have he : Even (4*d) := ⟨2*d,by omega⟩
  have ho : Odd (3*d) := Odd.mul (by decide : Odd 3) odd
  have hp : (d:ℝ) ≠ 0 := by
    exact_mod_cast (show d≠0 by obtain ⟨i,hi⟩:=odd;omega)
  have e3 : (↑(4*d:ℕ):ℝ)*w=π/3 := by
    dsimp [w];push_cast;field_simp;ring
  have e4 : (↑(3*d:ℕ):ℝ)*w=π/4 := by
    dsimp [w];push_cast;field_simp;ring
  have a := dist_pair u hu w (4*d)
  have b := dist_pair u hu w (3*d)
  dsimp only at a b
  rw [e3,ite_eq_left he,show (sin (π/3))^2=3/4 by
    nlinarith [Real.sin_sq_add_cos_sq (π/3),Real.cos_pi_div_three],
    show blochX u^2=1/3 by linarith] at a
  rw [e4,ite_eq_right (Nat.not_even_iff_odd.mpr ho),show (sin (π/4))^2=1/2 by
    rw [Real.sin_pi_div_four,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num,show blochX u^2=1/3 by linarith] at b
  norm_num only [show (4:ℝ)*(1-1/3)*(3/4)+0=2 by norm_num,
    show (16:ℝ)*(1-1/3)*(3/4)*(1-3/4)=2 by norm_num] at a
  norm_num only [show (4:ℝ)*(1-1/3)*(1/2)+4*(1/3)=8/3 by norm_num,
    show (16:ℝ)*(1-1/3)*(1/2)*(1-1/2)=8/3 by norm_num] at b
  exact ⟨a.1,a.2,b.1,b.2⟩

/-- R28. Cztery dokładne interwały dla krótkich odstępów wyznaczają nachylenie i arytmetykę próbkowania. -/
theorem classification (n p q : ℕ) (hn : 0<n) (hp : 2*p≤n) (hq : 2*q≤n)
    (u : SeedPair) (hu : normSq u=1) :
    fourReadings n p q u ↔ 3*blochX u^2=1 ∧ ∃ d : ℕ, Odd d ∧ n=12*d ∧ p=4*d ∧ q=3*d := by
  refine ⟨necessary n p q hn hp hq u hu,?_⟩
  rintro ⟨hx,d,odd,rfl,rfl,rfl⟩
  exact sufficient d odd u hu hx

def regularFour (f : SeedPair → SeedPair) (u : SeedPair) : Prop :=
  let a := direction u
  let b := direction (f u)
  let c := direction (f (f u))
  let d := direction (f (f (f u)))
  d2 a b = 8/3 ∧ d2 a c = 8/3 ∧ d2 a d = 8/3 ∧ d2 b c = 8/3 ∧
  d2 b d = 8/3 ∧ d2 c d = 8/3

def joint (f : SeedPair → SeedPair) (p q : ℕ) (u : SeedPair) : Prop :=
  (readTriple (f^[p]) u).im^2 = 1/16 ∧
  regularFour (f^[q]) u ∧ 27*(test (f^[q]) u)^2 = 256

private theorem two_strides (d : ℕ) (odd : Odd d) :
    (F (π/((12:ℝ)*d)))^[4*d] = Q (π/3) ∧
    (F (π/((12:ℝ)*d)))^[3*d] = F (π/4) := by
  have dn : d ≠ 0 := by obtain ⟨j,e⟩:=odd;omega
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast dn
  constructor
  · rw [show 4*d=2*(2*d) by omega,even_jump]
    congr 1
    push_cast
    field_simp
    ring
  · obtain ⟨k,e⟩ := (show Odd (3*d) from Odd.mul (by decide : Odd 3) odd)
    rw [e,odd_jump,←e]
    congr 1
    push_cast
    field_simp
    ring

/-- R27. Osobne odstępy 4d i 3d na tej samej orbicie. Parametr d musi być nieparzysty. -/
theorem one_archive (d : ℕ) (odd : Odd d) (u : SeedPair) (hn : normSq u=1) :
    joint (F (π/((12:ℝ)*d))) (4*d) (3*d) u ↔ 3*(blochX u)^2=1 := by
  obtain ⟨a,b⟩:=two_strides d odd
  rw [joint,a,b]
  have e : (readTriple (Q (π/3)) u).im^2=1/16 ↔ 3*(blochX u)^2=1 := by
    have hl : 0 < π/3 := by linarith [Real.pi_pos]
    have hr : π/3 < π/2 := by linarith [Real.pi_pos]
    rw [(maximal_frame u hn _ hl hr).2,frame_iff u hn _ hl hr]
    exact and_iff_right rfl
  rw [e]
  exact ⟨fun h=>h.1,fun h=>⟨h,tetrahedron u hn h,volume_attained u hn h⟩⟩

/-- R29, R30. Ten sam spinor realizuje obie figury dla 12 i 60. -/
theorem clock_12_and_60 :
    ∃ u : SeedPair, normSq u=1 ∧ 0<blochX u ∧ joint (F (π/12)) 4 3 u ∧ joint (F (π/60)) 20 15 u := by
  obtain ⟨u,h,s,e⟩:= witness
  refine ⟨u,h,e,?_,?_⟩
  · simpa only [Nat.cast_one,mul_one,Nat.mul_one] using
      (one_archive 1 (by decide) u h).mpr s
  · have hi := (one_archive 5 (by decide) u h).mpr s
    norm_num at hi
    exact hi

private theorem predictions (n p q : ℕ) (hn : 0<n) (hp : 2*p≤n) (hq : 2*q≤n)
    (u : SeedPair) (hu : normSq u=1) (obs : fourReadings n p q u) :
    joint (F (π/n)) p q u ∧ 12 ≤ n := by
  obtain ⟨hx,d,odd,rfl,rfl,rfl⟩ := necessary n p q hn hp hq u hu obs
  refine ⟨?_,by omega⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (one_archive d odd u hu).mpr hx

def extremal (n p q : ℕ) (u : SeedPair) : Prop :=
  ∀ (v : SeedPair), normSq v=1 → ∀ (w : ℝ) (i j : ℕ),
    (readTriple ((F w)^[i]) v).im^2 ≤ (readTriple ((F (π/n))^[p]) u).im^2 ∧
    (test ((F w)^[j]) v)^2 ≤ (test ((F (π/n))^[q]) u)^2

set_option maxHeartbeats 1300000 in
private theorem both_bounds (n p q : ℕ) (u : SeedPair) (hu : normSq u=1) :
    extremal n p q u ↔ (readTriple ((F (π/n))^[p]) u).im^2=1/16 ∧
      27*(test ((F (π/n))^[q]) u)^2=256 := by
  constructor
  · intro h
    obtain ⟨v,hv,_,z,_⟩:= clock_12_and_60
    obtain ⟨a,_,b⟩:=z
    obtain ⟨a',b'⟩:= h v hv (π/12) 4 3
    rw [a] at a'
    have hz := mul_le_mul_of_nonneg_left b' (by norm_num : (0:ℝ)≤27)
    rw [b] at hz
    exact ⟨le_antisymm (score_bound u hu (π/n) p).1 a',
       le_antisymm (volume_stride_bound u hu (π/n) q) hz⟩
  · rintro ⟨a,b⟩ v hv w i j
    rw [a]
    have hz := volume_stride_bound v hv w j
    rw [← b] at hz
    exact ⟨(score_bound v hv w i).1,le_of_mul_le_mul_left hz (by norm_num : (0:ℝ)<27)⟩

private theorem extrema_require_readings (n p q : ℕ) (u : SeedPair) (hu : normSq u=1)
    (opt : extremal n p q u) : fourReadings n p q u := by
  let w := π/(n:ℝ)
  obtain ⟨a,b⟩:=(both_bounds n p q u hu).mp opt
  obtain ⟨hx,ha⟩:=(score_bound u hu w p).2.mp a
  have ea : Odd q := by
    rcases Nat.even_or_odd q with e|e
    · obtain ⟨j,rfl⟩:=e
      rw [←two_mul,even_jump,original_zero] at b
      norm_num at b
    · exact e
  have hb : (sin (q*w))^2=1/2 := by
    obtain ⟨i,rfl⟩:=ea
    rw [odd_jump] at b
    exact volume_angle u hu hx _ b
  have aq:=dist_pair u hu w q
  have ap:=dist_pair u hu w p
  dsimp only at ap aq
  rw [hb,ite_eq_right (Nat.not_even_iff_odd.mpr ea),show blochX u^2=1/3 by linarith] at aq
  rw [show blochX u^2=1/3 by linarith] at ap
  have hh : distF w u p=2 ∧ distF w u (2*p)=2 := by
    by_cases ep : Even p
    · rw [ite_eq_left ep] at ha ap
      rw [ha] at ap
      constructor <;> linarith [ap.1,ap.2]
    · rw [ite_eq_right ep] at ha ap
      rw [show sin (p*w)^2 = 1/4 by linarith [sin_sq_add_cos_sq (p*w)]] at ap
      constructor <;> linarith [ap.1,ap.2]
  exact ⟨hh.1,hh.2,by change distF w u q=8/3;linarith [aq.1],
    by change distF w u (2*q)=8/3;linarith [aq.2]⟩

/-- R27. Dwa maksima w jednej historii F, przy próbkowaniu π/n i krótkich odstępach. -/
theorem common_extremum_iff (n p q : ℕ) (hn : 0<n) (hp : 2*p≤n) (hq : 2*q≤n)
    (u : SeedPair) (hu : normSq u=1) :
    extremal n p q u ↔ 3*blochX u^2=1 ∧ ∃ d : ℕ, Odd d ∧ n=12*d ∧ p=4*d ∧ q=3*d := by
  rw [←classification n p q hn hp hq u hu]
  refine ⟨extrema_require_readings n p q u hu,fun h => ?_⟩
  obtain ⟨⟨a,_,b⟩,_⟩:=predictions n p q hn hp hq u hu h
  exact (both_bounds n p q u hu).mpr ⟨a,b⟩

def record (g : SeedPair → SeedPair) (u : SeedPair) (k : ℕ) := direction (g^[k] u)

private theorem projected_iterates {g f : SeedPair → SeedPair}
    (read : ∀ u, ray (g u) = ray (f u)) (iso : PreservesPair f) (u : SeedPair) :
    record g u = record f u := by
  have e (k : ℕ) : ray (g^[k] u) = ray (f^[k] u) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',read]
      exact (chord_zero_iff _ _).mp ((chord_isometry iso _ _).trans ((chord_zero_iff _ _).mpr ih))
  funext k
  exact congrArg (fun p : ℝ × ℂ => (p.1, p.2.im, p.2.re)) (e k)

/-- R70, R79. Wybór gałęzi na promieniach wyznacza cały zapis kierunków. -/
theorem all_records {g : SeedPair → SeedPair} {w : ℝ} (h : ReadsF g w) (u : SeedPair) :
    record g u = record (F w) u :=
  projected_iterates h (admissible_F w).1 u

private theorem same_scores {g f : SeedPair → SeedPair} {u : SeedPair}
    (h : record g u = record f u) (k : ℕ) :
    (readTriple (g^[k]) u).im=(readTriple (f^[k]) u).im ∧ test (g^[k]) u=test (f^[k]) u := by
  have e (i : ℕ) : direction (g^[i] u) = direction (f^[i] u) := congrFun h i
  have a := triple_volume u (g^[k] u) (g^[k] (g^[k] u))
  have b := triple_volume u (f^[k] u) (f^[k] (f^[k] u))
  simp only [←Function.iterate_add_apply,e] at a b
  constructor
  · unfold readTriple
    simp only [←Function.iterate_add_apply]
    linarith
  · simp only [test,←Function.iterate_add_apply,e]

/-- R70, R79. Wspólne ostre ograniczenia w obu gałęziach. -/
theorem admissible_bounds {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u=1) (k : ℕ) :
    (readTriple (g^[k]) u).im^2 ≤ 1/16 ∧ 27*(test (g^[k]) u)^2 ≤ 256 := by
  rcases two_branches adm.1 adm.2 with a|a
  · obtain ⟨t,v⟩ := same_scores (projected_iterates a (admissible_Q w).1 u) k
    have q : (Q w)^[k] = Q (k*w) := funext (fun z => iterate_Q w z k)
    rw [t,v,q,original_zero]
    have m := (score_bound u hu (w/2) (2*k)).1
    rw [even_jump,show ((↑(2*k:ℕ)):ℝ)*(w/2) = k*w by push_cast; ring] at m
    exact ⟨m,by norm_num⟩
  · obtain ⟨t,v⟩ := same_scores (all_records a u) k
    rw [t,v]
    exact ⟨(score_bound _ hu _ _).1,volume_stride_bound _ hu _ _⟩

/-- R79, R70. Niezerowy wyznacznik różnic wyklucza Q w klasie dopuszczalnej. -/
theorem volume_selects {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (k : ℕ) (nz : test (g^[k]) u ≠ 0) : ReadsF g w := by
  rcases two_branches adm.1 adm.2 with a|a
  · have eq (z : SeedPair) : blochX (g z) = blochX z :=
      (congrArg Prod.fst (a z)).trans (Q_fixes_blochX w z)
    exact (nz (fixed_axis_flat eq u k)).elim
  · exact a

def bestReadings (g : SeedPair → SeedPair) (u : SeedPair) (p q : ℕ) : Prop :=
  ∀ f w, Admissible f w → ∀ v, normSq v=1 → ∀ i j : ℕ,
    (readTriple (f^[i]) v).im^2 ≤ (readTriple (g^[p]) u).im^2 ∧
    (test (f^[j]) v)^2 ≤ (test (g^[q]) u)^2

set_option maxHeartbeats 800000 in
/-- R70. Klasyfikacja po projekcji dla wszystkich dopuszczalnych map przy π/n. -/
theorem best_iff (n p q : ℕ) (hn : 0<n) (hp : 2*p≤n) (hq : 2*q≤n)
    (g : SeedPair → SeedPair) (adm : Admissible g (π/n)) (u : SeedPair) (hu : normSq u=1) :
    bestReadings g u p q ↔ ReadsF g (π/n) ∧ 3*blochX u^2=1 ∧
    ∃ d : ℕ, Odd d ∧ n=12*d ∧ p=4*d ∧ q=3*d := by
  constructor
  · intro mx
    obtain ⟨v,hv,_,z,_⟩:=clock_12_and_60
    have eq := z.2.2
    have lower := (mx _ _ (admissible_F (π/12)) v hv 4 3).2
    have h := volume_selects adm u q (by intro bad;rw [bad,zero_pow (by decide : 2≠0)] at lower; linarith only [eq,lower])
    refine ⟨h,(common_extremum_iff n p q hn hp hq u hu).mp ?_⟩
    intro v hv w i j
    have a:=mx _ w (admissible_F w) v hv i j
    rwa [(same_scores (all_records h u) p).1,(same_scores (all_records h u) q).2] at a
  · rintro ⟨h,b⟩ f w ad v hv i j
    have a:=(common_extremum_iff n p q hn hp hq u hu).mpr b
    obtain ⟨ht,hv'⟩:=(both_bounds n p q u hu).mp a
    rw [(same_scores (all_records h u) p).1,(same_scores (all_records h u) q).2,ht]
    exact ⟨(admissible_bounds ad v hv i).1,by linarith only [hv',(admissible_bounds ad v hv j).2]⟩

private theorem root_equation (w : ℝ) (k : ℕ) (r : ℝ) (hr : cos (2*(k*w))=r) :
    let a:=(phaseStep w)^k
    a^2+1=2*(r:ℂ)*a := by
  rw [unit_turn]
  have e:=Real.sin_sq_add_cos_sq (2*(k*w))
  rw [hr] at e
  have ev : (↑(sin (2*(k*w))):ℂ)^2+(r:ℂ)^2=1 := by exact_mod_cast e
  simp only [rot,hr]
  linear_combination ((↑(sin (2*(k*w))):ℂ)^2)*Complex.I_sq - ev

private theorem free_bounds {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u=1) (p q : ℕ) :
    bestReadings g u p q ↔
      (readTriple (g^[p]) u).im^2=1/16 ∧ 27*(test (g^[q]) u)^2=256 := by
  constructor
  · intro mx
    obtain ⟨v,hv,_,z,_⟩:=clock_12_and_60
    obtain ⟨t,s⟩:=mx _ _ (admissible_F (π/12)) v hv 4 3
    exact ⟨le_antisymm (admissible_bounds adm u hu p).1 (z.1 ▸ t),
      le_antisymm (admissible_bounds adm u hu q).2 (by linarith only [s,z.2.2])⟩
  · rintro ⟨h,k⟩ f t h' v hv i j
    rw [h]
    exact ⟨(admissible_bounds h' v hv i).1,by linarith only [k,(admissible_bounds h' v hv j).2]⟩

/-- R79. Czworościan wyznacza nieparzyste q i rząd cztery. -/
theorem forces_quarter (w : ℝ) (u : SeedPair) (hu : normSq u=1) (hx : 3*blochX u^2=1) (q : ℕ)
    (b : 27*(test ((F w)^[q]) u)^2=256) :
    Odd q ∧ orderOf ((phaseStep w)^q)=4 := by
  rcases Nat.even_or_odd q with h|h
  · obtain ⟨i,rfl⟩:=h
    rw [←two_mul,even_jump,original_zero] at b;norm_num at b
  · refine ⟨h,?_⟩
    obtain ⟨i,rfl⟩:=h
    rw [odd_jump] at b
    have e := volume_angle u hu hx _ b
    have y := root_equation w (2*i+1) 0 (by rw [cos_two_mul'];linarith only [e,sin_sq_add_cos_sq ((↑(2*i+1:ℕ):ℝ)*w)])
    apply fourth_root
    dsimp only at y
    rw [Complex.ofReal_zero,mul_zero,zero_mul] at y
    exact eq_neg_of_add_eq_zero_left y

/-- R79. Podzielność przez cztery wyklucza alternatywę z nieparzystym p. -/
theorem forces_third (w : ℝ) (u : SeedPair) (hu : normSq u=1) (p : ℕ)
    (a : (readTriple ((F w)^[p]) u).im^2=1/16)
    (hf : 4 ∣ orderOf (phaseStep w)) :
    Even p ∧ orderOf ((phaseStep w)^p)=3 := by
  have h:=((score_bound u hu w p).2.mp a).2
  by_cases ep : Even p
  · rw [ite_eq_left ep] at h
    have e:=root_equation w p (-(1/2)) (by rw [cos_two_mul'];linarith only [h,sin_sq_add_cos_sq (p*w)])
    dsimp only at e
    push_cast at e
    refine ⟨ep,third_root _ ?_⟩
    linear_combination e
  · rw [ite_eq_right ep] at h
    have e:=root_equation w p (1/2) (by rw [cos_two_mul,h];norm_num)
    dsimp only at e
    push_cast at e
    have z : ((phaseStep w)^p)^3= -1 := by linear_combination ((phaseStep w)^p+1)*e
    have r : (phaseStep w)^(p*6)=1 := by
      rw [pow_mul,show 6=3*2 by decide,pow_mul,z];norm_num
    have hd:=hf.trans (orderOf_dvd_of_pow_eq_one r)
    obtain ⟨i,hi⟩:= Nat.not_even_iff_odd.mp ep
    omega

/-- R79. Z dwóch ekstremów przy dowolnym stałym kącie wynika najmniejszy dodatni okres 12d. -/
theorem return_forced {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u=1) (p q : ℕ) (mx : bestReadings g u p q) :
    ReadsF g w ∧ 3*blochX u^2=1 ∧ Even p ∧ Odd q ∧ orderOf ((phaseStep w)^p)=3 ∧
      orderOf ((phaseStep w)^q)=4 ∧
      ∃ d : ℕ, Odd d ∧ orderOf (phaseStep w)=12*d ∧
      ∀ j : ℕ, blochC (g^[j] u) = blochC u ↔ 12*d ∣ j := by
  obtain ⟨a,b⟩:=(free_bounds adm u hu p q).mp mx
  have h:=volume_selects adm u q (by intro bad;rw [bad] at b;norm_num at b)
  rw [(same_scores (all_records h u) p).1] at a
  rw [(same_scores (all_records h u) q).2] at b
  have hx:=((score_bound u hu w p).2.mp a).1
  obtain ⟨oq,ofour⟩:=forces_quarter w u hu hx q b
  have four : 4 ∣ orderOf (phaseStep w) := ofour ▸ orderOf_pow_dvd (x:=phaseStep w) q
  obtain ⟨ep,othree⟩:=forces_third w u hu p a four
  obtain ⟨d,hd,he⟩:=order_twelve_forced othree oq ofour
  refine ⟨h,hx,ep,oq,othree,ofour,d,hd,he,?_⟩
  have nz : blochC u≠0 := by
    intro e
    have j:=bloch_radius_identity u
    rw [hu,e,norm_zero] at j
    linarith only [j,hx]
  intro j
  have eq : blochC (g^[j] u)=(phaseStep w)^j*blochC u := by
    induction j with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',adm.2,ih,pow_succ' (phaseStep w) k,mul_assoc,phaseStep]
  rw [eq,←he,orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun e=>mul_right_cancel₀ nz (e.trans (one_mul _).symm),fun e=> by rw [e,one_mul]⟩

/-- R29. Ścisłe minimum w rodzinie próbkowanej z krótkimi odstępami.
Świadek realizuje dokładnie cztery wymagane interwały i oba ekstrema. -/
theorem first_sampled_clock :
    (∀ n p q, 0 < n → 2*p ≤ n → 2*q ≤ n → ∀ u, normSq u = 1 →
      fourReadings n p q u → 12 ≤ n) ∧
    ∃ u, normSq u = 1 ∧ fourReadings 12 4 3 u ∧ joint (F (π/12)) 4 3 u := by
  constructor
  · intro n p q hn hp hq u hu h
    exact (predictions n p q hn hp hq u hu h).2
  obtain ⟨u,hu,hx,_⟩ := witness
  have h := sufficient 1 (by decide) u hu hx
  have j := (predictions 12 4 3 (by decide) (by decide) (by decide) u hu h).1
  norm_num at j
  exact ⟨u,hu,h,j⟩

/-- R79. Minimalność dotyczy powrotu C, również gdy nie założono okresowości. -/
theorem least_dial_period {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q) :
    12 ≤ orderOf (phaseStep w) ∧
    IsLeast {k : ℕ | 0 < k ∧ blochC (g^[k] u) = blochC u} (orderOf (phaseStep w)) := by
  obtain ⟨_,_,_,_,_,_,d,⟨j,hj⟩,he,h⟩ := return_forced adm u hu p q mx
  rw [he]
  refine ⟨by omega,⟨by omega, (h _).mpr (dvd_refl _)⟩,?_⟩
  intro k hk
  exact Nat.le_of_dvd hk.1 ((h k).mp hk.2)

/-- R79. Konsekwencja użyteczna dla późniejszej kontroli R100.
Najmniejszy okres jest parzysty, obie współrzędne są niezerowe.
Nie wyprowadzamy tu klasyfikacji sygnatur orbit. -/
theorem live_dial_hypotheses {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q) :
    blochX u ≠ 0 ∧ blochC u ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧
      IsLeast {k : ℕ | 0 < k ∧ blochC (g^[k] u) = blochC u} (2*n) := by
  obtain ⟨_,hx,_,_,_,_,d,⟨j,hj⟩,he,_⟩ := return_forced adm u hu p q mx
  refine ⟨fun e => by rw [e] at hx; norm_num at hx, ?_,6*d,by omega,?_⟩
  · intro e
    have r := bloch_radius_identity u
    rw [hu,e,norm_zero] at r
    linarith
  · rw [show 2*(6*d) = orderOf (phaseStep w) by omega]
    exact (least_dial_period adm u hu p q mx).2

/-- R82. Liczba 12 jest osiągalnym minimum po wszystkich dopuszczalnych
stałych kątach i jednostkowych stanach spełniających oba kryteria. -/
theorem minimum_twelve :
    IsLeast {n : ℕ | ∃ (g : SeedPair → SeedPair) (w : ℝ) (u : SeedPair) (p q : ℕ),
      Admissible g w ∧ normSq u = 1 ∧ bestReadings g u p q ∧ orderOf (phaseStep w) = n} 12 := by
  constructor
  · obtain ⟨u,hu,_,h,_⟩ := clock_12_and_60
    have ho := sampled_order (n:=12) (by decide)
    norm_num at ho
    exact ⟨_,_,u,4,3,admissible_F (π/12),hu,
      (free_bounds (admissible_F _) _ hu 4 3).mpr ⟨h.1,h.2.2⟩,ho⟩
  · rintro n ⟨g,w,u,p,q,ha,hu,h,rfl⟩
    exact (least_dial_period ha u hu p q h).1

/-- R82. Przy niewymiernym w/π i niezerowym C nie ma dokładnego powrotu. -/
theorem no_return_irrational (w : ℝ) (hi : Irrational (w/π))
    (u : SeedPair) (hc : blochC u ≠ 0) (k : ℕ) (hk : 0 < k) :
    blochC ((F w)^[k] u) ≠ blochC u := by
  intro h
  rw [iterate_F_blochC,unit_turn] at h
  have one : rot (2*(k*w)) = 1 := mul_right_cancel₀ hc (h.trans (one_mul _).symm)
  have he := congrArg Complex.im one
  simp only [rot,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,zero_mul,one_mul,zero_add,Complex.one_im] at he
  obtain ⟨z,hz⟩ := Real.sin_eq_zero_iff.mp he
  apply (hi.natCast_mul (show 2*k ≠ 0 by omega)).ne_int z
  push_cast
  field_simp [Real.pi_pos.ne']
  linarith

def nearSixty : ℝ := π/60 + π * √2 / 10^15

private theorem perturbation :
    Irrational (nearSixty / π) ∧ |nearSixty - π/60| < 1 / 10^14 := by
  constructor
  · have h := (irrational_sqrt_two.div_natCast (m:=10^15) (by norm_num)).ratCast_add (1/60 : ℚ)
    rw [show nearSixty/π = 1/60 + √2/10^15 by
      unfold nearSixty
      field_simp [Real.pi_pos.ne']]
    push_cast at h
    convert h using 2
    norm_num
  · unfold nearSixty
    rw [add_sub_cancel_left,abs_of_pos (by positivity)]
    have b : √2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have c := mul_lt_mul_of_pos_left b Real.pi_pos
    linarith [Real.pi_lt_four]

private theorem cube_bound (a b : ℝ) : |sin a ^ 3 - sin b ^ 3| ≤ 3 * |a-b| := by
  have hx : |sin a| ≤ 1 := abs_sin_le_one _
  have hy : |sin b| ≤ 1 := abs_sin_le_one _
  have hs : |sin a^2 + sin a*sin b + sin b^2| ≤ 3 := by
    refine le_trans (abs_add_le _ _) ?_
    have m := abs_add_le (sin a^2) (sin a*sin b)
    rw [abs_mul,abs_pow] at m
    rw [abs_pow]
    nlinarith [abs_nonneg (sin a),abs_nonneg (sin b),mul_le_mul hx hy (abs_nonneg _) zero_le_one]
  rw [show sin a ^ 3 - sin b ^ 3 = (sin a^2+sin a*sin b+sin b^2)*(sin a-sin b) by ring,abs_mul]
  exact mul_le_mul hs (abs_sin_sub_sin_le _ _) (abs_nonneg _) (by norm_num)

private theorem fourth_bound (a b : ℝ) :
    |cos a*sin a^3 - cos b*sin b^3| ≤ 4 * |a-b| := by
  rw [show cos a*sin a^3 - cos b*sin b^3 =
      cos a*(sin a^3 - sin b^3) + sin b^3*(cos a-cos b) by ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_pow]
  have c := mul_le_mul (abs_cos_le_one a) (cube_bound a b) (abs_nonneg _) zero_le_one
  have s := mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one b) (n:=3))
    (abs_cos_sub_cos_le a b) (abs_nonneg _) zero_le_one
  linarith

private theorem triangle_near (u : SeedPair) (hu : normSq u=1) (hx : 3*blochX u^2=1)
    (w t : ℝ) :
    |(readTriple ((F w)^[20]) u).im - (readTriple ((F t)^[20]) u).im| ≤ 160 * |w-t| := by
  rw [show (20:ℕ) = 2*10 by decide,even_jump,even_jump,loop_formula u hu,loop_formula u hu]
  have x : |blochX u| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have y : |1-blochX u^2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have a : |(-2:ℝ)*blochX u*(1-blochX u^2)| ≤ 2 := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul x y (abs_nonneg _) zero_le_one]
  rw [mul_assoc _ (cos _) _,mul_assoc _ (cos _) _,←mul_sub,abs_mul]
  refine le_trans (mul_le_mul a (fourth_bound _ _) (abs_nonneg _) (by norm_num)) ?_
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (↑(2*10:ℕ):ℝ))]
  push_cast
  exact le_of_eq (by ring)

private theorem volume_near (u : SeedPair) (hu : normSq u=1) (hx : 3*blochX u^2=1)
    (w t : ℝ) :
    |test ((F w)^[15]) u - test ((F t)^[15]) u| ≤ 720 * |w-t| := by
  have a : |(8:ℝ)*blochX u*(2/3)| ≤ 8 := by rw [abs_le]; constructor <;> nlinarith
  have h : (blochC u).im^2+(blochC u).re^2 = 2/3 := by
    have e := bloch_radius_identity u
    rw [hu,←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at e
    linarith
  have f (v : ℝ) : test ((F v)^[15]) u = 8*blochX u*(2/3)*sin (30*v)^3 := by
    rw [show (15:ℕ)=2*7+1 by decide,odd_jump,rank_formula,h]
    push_cast
    ring_nf
  rw [f,f,←mul_sub,abs_mul]
  refine le_trans (mul_le_mul a (cube_bound _ _) (abs_nonneg _) (by norm_num)) ?_
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<30)]
  exact le_of_eq (by ring)

private theorem small_error {e δ A : ℝ} (h : e ≤ A * δ)
    (hd : δ < 1 / 10^14) (ha : 0 < A) (hA : A ≤ 720) : e < 1 / 10^10 := by
  apply h.trans_lt
  exact (mul_lt_mul_of_pos_left hd ha).trans
    ((mul_le_mul_of_nonneg_right hA (by positivity : (0:ℝ) ≤ 1 / 10^14)).trans_lt (by norm_num))

/-- R82. Krok π/60 + π√2/10¹⁵ przechodzi oba progi 10⁻¹⁰ z ilustracji
dla p = 20, q = 15, mimo że nigdy nie odtwarza wskazówki. Oszacowanie
dotyczy samych sygnałów, więc również ich wartości bezwzględnych. -/
theorem irrational_tolerance :
    Irrational (nearSixty / π) ∧ ∃ u : SeedPair, normSq u = 1 ∧ 3*blochX u^2 = 1 ∧
      (readTriple ((F (π/60))^[20]) u).im^2 = 1/16 ∧ 27*test ((F (π/60))^[15]) u^2 = 256 ∧
      |(readTriple ((F nearSixty)^[20]) u).im - (readTriple ((F (π/60))^[20]) u).im| < 1/10^10 ∧
      |test ((F nearSixty)^[15]) u - test ((F (π/60))^[15]) u| < 1/10^10 ∧
      ∀ k : ℕ, 0 < k → blochC ((F nearSixty)^[k] u) ≠ blochC u := by
  obtain ⟨hi,hδ⟩ := perturbation
  obtain ⟨u,hu,hx,_⟩ := witness
  have pair := (one_archive 5 (by decide) u hu).mpr hx
  norm_num at pair
  have hc : blochC u ≠ 0 := by
    intro eq
    have hr := bloch_radius_identity u
    rw [hu,eq,norm_zero] at hr
    linarith
  have ht := triangle_near u hu hx nearSixty (π/60)
  have hv := volume_near u hu hx nearSixty (π/60)
  refine ⟨hi,u,hu,hx,pair.1,pair.2.2,?_,?_,no_return_irrational _ hi u hc⟩
  · generalize |(readTriple ((F nearSixty)^[20]) u).im - (readTriple ((F (π/60))^[20]) u).im| = e at ht ⊢
    exact small_error ht hδ (by norm_num) (by norm_num)
  · generalize |test ((F nearSixty)^[15]) u - test ((F (π/60))^[15]) u| = e at hv ⊢
    exact small_error hv hδ (by norm_num) (by norm_num)

/-- R30. Dla próbkowania π/n dolna granica 60 dotyczy trzech kanałów.
Świadek z p = 20, q = 15 realizuje równocześnie cztery interwały i obie figury. -/
theorem first_three :
    (∀ n p q, 0 < n → 2*p ≤ n → 2*q ≤ n → ∀ u, normSq u = 1 →
      fourReadings n p q u → n.primeFactors.card = 3 → 60 ≤ n) ∧
    ∃ u, normSq u = 1 ∧ fourReadings 60 20 15 u ∧ joint (F (π/60)) 20 15 u ∧
      (60:ℕ).primeFactors.card = 3 := by
  constructor
  · intro n p q hn hp hq u hu h h3
    obtain ⟨_,d,_,he,_⟩ := (classification n p q hn hp hq u hu).mp h
    exact Channels.first_three hn ⟨d,he⟩ h3.ge
  obtain ⟨u,hu,hx,_⟩ := witness
  have h := (one_archive 5 (by decide) u hu).mpr hx
  norm_num at h
  exact ⟨u,hu,sufficient 5 (by decide) u hu hx,h,Channels.sixty_witness.1⟩

private theorem forced_factor {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q) :
    0 < orderOf (phaseStep w) ∧ 12 ∣ orderOf (phaseStep w) := by
  obtain ⟨_,_,_,_,_,_,d,⟨j,hj⟩,he,_⟩ := return_forced adm u hu p q mx
  exact ⟨by omega,d,he⟩

/-- R81, R82. Przy dowolnym stałym kącie z dwóch dokładnych maksimów wynika
dolna granica 12. Trzy czynniki pierwsze podnoszą ją do 60. -/
theorem free_minimum {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q) :
    12 ≤ orderOf (phaseStep w) ∧
    ((orderOf (phaseStep w)).primeFactors.card = 3 → 60 ≤ orderOf (phaseStep w)) := by
  obtain ⟨hn,h12⟩ := forced_factor adm u hu p q mx
  exact ⟨Nat.le_of_dvd hn h12,fun h => Channels.first_three hn h12 h.ge⟩

/-- R14, R81. Trzy etykiety pełnej rodziny na wyprowadzonym cyklu dają
granicę 60. Każda etykieta odróżnia przeciwne zwroty pojedynczego kroku. -/
theorem three_labels {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q)
    {ι : Type} [Fintype ι] {Y : ι → Type} {a : ∀ i, ZMod (orderOf (phaseStep w)) → Y i}
    (c : Channels.Complete a) (three : Fintype.card ι = 3) :
    60 ≤ orderOf (phaseStep w) ∧ ∀ i, Channels.Oriented (a i) := by
  obtain ⟨hn,h12⟩ := forced_factor adm u hu p q mx
  exact Channels.first_three_labels hn h12 c three

/-- R79, R81. Wniosek o podzielności przez 60 wymaga osobnego czynnika 5. -/
theorem multiple_of_sixty {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q)
    (h5 : 5 ∣ orderOf (phaseStep w)) :
    60 ≤ orderOf (phaseStep w) ∧ 60 ∣ orderOf (phaseStep w) := by
  obtain ⟨hn,h12⟩ := forced_factor adm u hu p q mx
  exact min_three_prime_clock_60 h12 h5 hn

/-- R82, R29, R30, R81. Osiągnięcie obu minimów przy tym samym stanie. -/
theorem precise_witness :
    ∃ u : SeedPair, normSq u = 1 ∧ bestReadings (F (π/12)) u 4 3 ∧
      bestReadings (F (π/60)) u 20 15 ∧ orderOf (phaseStep (π/12)) = 12 ∧
      orderOf (phaseStep (π/60)) = 60 ∧ (60:ℕ).primeFactors.card = 3 := by
  obtain ⟨u,hu,_,t,v⟩ := clock_12_and_60
  have ha := sampled_order (n:=12) (by decide)
  have hb := sampled_order (n:=60) (by decide)
  norm_num at ha hb
  exact ⟨u,hu,(free_bounds (admissible_F _) _ hu 4 3).mpr ⟨t.1,t.2.2⟩,
    (free_bounds (admissible_F _) _ hu 20 15).mpr ⟨v.1,v.2.2⟩,ha,hb,Channels.sixty_witness.1⟩

/-- R81. Najmniejszy okres wśród realizacji obu ekstremów z pełną rodziną
trzech nierozkładalnych etykiet. Nie wymagamy a priori orientacji etykiet. -/
theorem minimum_sixty :
    IsLeast {n : ℕ | (∃ (g : SeedPair → SeedPair) (w : ℝ) (u : SeedPair) (p q : ℕ),
      Admissible g w ∧ normSq u = 1 ∧ bestReadings g u p q ∧ orderOf (phaseStep w) = n) ∧
      ∃ a : Fin 3 → ZMod n → ZMod n, Channels.Complete a} 60 := by
  constructor
  · obtain ⟨u,hu,_,m,_,ho,_⟩ := precise_witness
    obtain ⟨a,c,_⟩ := Channels.oriented_sixty
    exact ⟨⟨_,_,u,20,15,admissible_F (π/60),hu,m,ho⟩,a,c⟩
  · rintro n ⟨⟨g,w,u,p,q,ha,hu,h,rfl⟩,a,c⟩
    exact (three_labels ha u hu p q h c (Fintype.card_fin 3)).1

/-- R30, R81. Oba ekstrema i trzy kanały przy okresie 84 nie implikują
czynnika 5. Ten kontrprzykład realizuje także cztery interwały R28. -/
theorem orbit_eighty_four :
    (∃ u : SeedPair, normSq u = 1 ∧ fourReadings 84 28 21 u ∧
      bestReadings (F (π/84)) u 28 21 ∧
      IsLeast {k : ℕ | 0 < k ∧ blochC ((F (π/84))^[k] u) = blochC u} 84) ∧
      orderOf (phaseStep (π/84)) = 84 ∧ (84:ℕ).primeFactors.card = 3 ∧
      Channels.ThreeOriented 84 ∧ ¬ 5 ∣ 84 ∧ ¬ 60 ∣ 84 := by
  obtain ⟨_,_,hc,h5,h60,_,_,_,ha⟩ := Channels.eighty_four
  obtain ⟨u,hu,hx,_⟩ := witness
  have j := (one_archive 7 (by decide) u hu).mpr hx
  have ho := sampled_order (n:=84) (by decide)
  norm_num at j ho
  have h := (free_bounds (admissible_F (π/84)) u hu 28 21).mpr ⟨j.1,j.2.2⟩
  have least := (least_dial_period (admissible_F _) u hu 28 21 h).2
  rw [ho] at least
  exact ⟨⟨u,hu,sufficient 7 (by decide) u hu hx,h,least⟩,ho,hc,ha,h5,h60⟩

#print axioms SeedCore.L1_GeometricExtremaToClock.dotB
#print axioms SeedCore.L1_GeometricExtremaToClock.frame
#print axioms SeedCore.L1_GeometricExtremaToClock.strength
#print axioms SeedCore.L1_GeometricExtremaToClock.d2
#print axioms SeedCore.L1_GeometricExtremaToClock.distF
#print axioms SeedCore.L1_GeometricExtremaToClock.fourReadings
#print axioms SeedCore.L1_GeometricExtremaToClock.regularFour
#print axioms SeedCore.L1_GeometricExtremaToClock.joint
#print axioms SeedCore.L1_GeometricExtremaToClock.extremal
#print axioms SeedCore.L1_GeometricExtremaToClock.record
#print axioms SeedCore.L1_GeometricExtremaToClock.bestReadings
#print axioms SeedCore.L1_GeometricExtremaToClock.nearSixty
#print axioms sampled_order
#print axioms frame_iff
#print axioms maximal_frame
#print axioms attainment
#print axioms volume_bound
#print axioms tetrahedron
#print axioms volume_attained
#print axioms score_bound
#print axioms classification
#print axioms one_archive
#print axioms clock_12_and_60
#print axioms common_extremum_iff
#print axioms all_records
#print axioms admissible_bounds
#print axioms volume_selects
#print axioms best_iff
#print axioms forces_quarter
#print axioms forces_third
#print axioms return_forced
#print axioms first_sampled_clock
#print axioms least_dial_period
#print axioms live_dial_hypotheses
#print axioms minimum_twelve
#print axioms no_return_irrational
#print axioms irrational_tolerance
#print axioms first_three
#print axioms free_minimum
#print axioms three_labels
#print axioms multiple_of_sixty
#print axioms precise_witness
#print axioms minimum_sixty
#print axioms orbit_eighty_four

end SeedCore.L1_GeometricExtremaToClock
end

namespace SeedCore.L1_GeometricExtremaToClock.Channels
#print axioms Predictable
#print axioms Free
#print axioms Varies
#print axioms Split
#print axioms Refines
#print axioms Indivisible
#print axioms Represents
#print axioms Primary
#print axioms split_idempotent
#print axioms autonomy_iff
#print axioms indivisible_iff_primary
#print axioms Factors
#print axioms side
#print axioms splitClock
#print axioms beam
#print axioms primary_iff
#print axioms forced_axis
#print axioms Complete
#print axioms complete_iff
#print axioms labelingEquiv
#print axioms encoding
#print axioms isolated_step
#print axioms length_forced
#print axioms period_iff
#print axioms axes_forced
#print axioms no_equal_lengths
#print axioms exists_complete
#print axioms range_card
#print axioms observed_lengths
#print axioms product_lengths
#print axioms Oriented
#print axioms oriented_iff
#print axioms oriented_product_minimum
#print axioms shortest_oriented
#print axioms shortest
#print axioms all_oriented_iff
#print axioms ThreeOriented
#print axioms three_oriented_iff
#print axioms oriented_sixty
#print axioms oriented_minimum
#print axioms unoriented_minimum
#print axioms third_prime
#print axioms first_three
#print axioms first_three_labels
#print axioms sixty_witness
#print axioms first_three_minimum
#print axioms eighty_four
#print axioms one_hundred_five

end SeedCore.L1_GeometricExtremaToClock.Channels
