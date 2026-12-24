import SeedCore.L1_GeometricExtremaToClock

/-!
# Fala 31B · L1 · Rozkład kroku i sygnatura historii

R123 rozdziela algebraiczne rozwiązania i wybór względnie pierwszych rzędów.
R100 wymaga dokładnego rzędu i niezerowych obu odczytów. Sam powrót nie wystarcza.
-/

set_option autoImplicit false

/-!
# R123 i R100 · rozkład fazy i sygnatura okresu

R123 rozdziela równania faz od dodatkowego kryterium względnej pierwszości.
Skan dotyczy zgodności odczytów, bez założenia o dynamice pola i bez wyboru
bezwzględnego czasu próbkowania.

R100 używa najmniejszego dodatniego okresu niezerowego odczytu C na gałęzi F.
Kierunki mają kolejność (X, Im C, Re C). Klasyfikacja orbit nie wymaga
normalizacji. Wniosek o stopniu dotyczy rzeczywistych odczytów na ustalonym
zbiorze jednostkowym X² = x² ze współczynnikami zależnymi od X.
-/

noncomputable section

namespace SeedCore.L1_PhaseSplitAndPeriodSignature

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry SeedCore.L1_Clock12_60
open SeedCore.L1_GeometricExtremaToClock
open Finset

/-- R100, R123. Dokładny rząd 2n daje w połowie okresu przeciwny znak. -/
theorem halfway_neg {z : ℂ} {n : ℕ} (hn : 0 < n) (per : orderOf z = 2*n) :
    z^n = -1 := by
  have h := (IsPrimitiveRoot.iff_orderOf.mpr per).pow_of_dvd hn.ne' (dvd_mul_left n 2)
  rw [Nat.mul_div_cancel _ hn] at h
  exact h.eq_neg_one_of_two_right

/-- R100, R123. Odczyty wszystkich iteracji dopuszczalnej gałęzi F. -/
theorem iter_read {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    (k : ℕ) (u : SeedPair) :
    blochX (g^[k] u) = (-1 : ℝ)^k * blochX u ∧
    blochC (g^[k] u) = (phaseStep w)^k * blochC u ∧
    normSq (g^[k] u) = normSq u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step (v : SeedPair) : blochX (g v) = -blochX v :=
      (congrArg Prod.fst (sel v)).trans (F_negates_blochX w v)
    rw [Function.iterate_succ_apply', step, adm.2, adm.1.1, ih.1, ih.2.1, ih.2.2,
      pow_succ' (-1 : ℝ), pow_succ' (phaseStep w), phaseStep, mul_assoc (-1 : ℝ),
      neg_one_mul, mul_assoc (rot w ^ 2)]
    exact ⟨rfl, rfl, rfl⟩

section PhaseSplit

/-- R123. Oba dopuszczalne pierwsze czynniki są przeciwne i mają kwadrat −1. -/
theorem quarter_factors {ζ : ℂ} (per : orderOf ζ = 60) :
    ζ^45 = -(ζ^15) ∧ (ζ^45)^2 = -1 ∧ (ζ^15)^2 = -1 := by
  have half : ζ^30 = -1 := halfway_neg (n := 30) (by decide) per
  have opp : ζ^45 = -(ζ^15) := by
    rw [show 45 = 30 + 15 by decide, pow_add, half, neg_one_mul]
  have sq : (ζ^15)^2 = -1 := by rw [← pow_mul]; exact half
  exact ⟨opp, by rw [opp, neg_sq, sq], sq⟩

/-- R123. W ℂ nie ma innych rozwiązań równania p² = −1. -/
theorem fourth_factors {ζ p : ℂ} (per : orderOf ζ = 60) (h : p^2 = -1) :
    p = ζ^45 ∨ p = ζ^15 := by
  obtain ⟨opp, _, sq⟩ := quarter_factors per
  rw [opp, or_comm]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans sq.symm)

/-- R123. Oba iloczyny odtwarzają krok ζ, ale drugie czynniki mają różne rzędy. -/
theorem sixty_factors {ζ : ℂ} (per : orderOf ζ = 60) :
    ζ^45 * ζ^16 = ζ ∧ ζ^15 * ζ^46 = ζ ∧
    orderOf (ζ^45) = 4 ∧ orderOf (ζ^15) = 4 ∧
    orderOf (ζ^16) = 15 ∧ orderOf (ζ^46) = 30 := by
  have full : ζ^60 = 1 := (IsPrimitiveRoot.iff_orderOf.mpr per).pow_eq_one
  have cycle : ζ^61 = ζ := by rw [pow_succ, full, one_mul]
  obtain ⟨_, a, b⟩ := quarter_factors per
  refine ⟨by rw [← pow_add]; exact cycle, by rw [← pow_add]; exact cycle,
    fourth_root _ a, fourth_root _ b, ?_, ?_⟩
  · rw [orderOf_pow' _ (by decide), per]
    decide
  · rw [orderOf_pow' _ (by decide), per]
    decide

/-- R123. Pełna równoważność dwóch równań z listą par, bez wymogu względnej pierwszości. -/
theorem phase_split_iff {ζ p s : ℂ} (per : orderOf ζ = 60) :
    p^2 = -1 ∧ p*s = ζ ↔ (p = ζ^45 ∧ s = ζ^16) ∨ (p = ζ^15 ∧ s = ζ^46) := by
  obtain ⟨a, b, _⟩ := sixty_factors per
  obtain ⟨_, qa, qb⟩ := quarter_factors per
  constructor
  · rintro ⟨q, eq⟩
    have nz : p ≠ 0 := by intro h; rw [h] at q; norm_num at q
    rcases fourth_factors per q with rfl | rfl
    · exact .inl ⟨rfl, mul_left_cancel₀ nz (eq.trans a.symm)⟩
    · exact .inr ⟨rfl, mul_left_cancel₀ nz (eq.trans b.symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨qa, a⟩
    · exact ⟨qb, b⟩

/-- R123. Względna pierwszość wybiera dokładnie parę o rzędach 4 i 15.
Same równania dopuszczają także parę o rzędach 4 i 30. -/
theorem phase_split {ζ p s : ℂ} (per : orderOf ζ = 60) (q : p^2 = -1) (eq : p*s = ζ) :
    orderOf p = 4 ∧
    ((p = ζ^45 ∧ s = ζ^16 ∧ orderOf s = 15) ∨
     (p = ζ^15 ∧ s = ζ^46 ∧ orderOf s = 30)) ∧
    (Nat.Coprime (orderOf p) (orderOf s) ↔ p = ζ^45 ∧ s = ζ^16) := by
  obtain ⟨_, _, a, b, c, d⟩ := sixty_factors per
  rcases (phase_split_iff per).mp ⟨q, eq⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨a, .inl ⟨rfl, rfl, c⟩, ?_⟩
    rw [a, c]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by decide⟩
  · refine ⟨b, .inr ⟨rfl, rfl, d⟩, ?_⟩
    rw [b, d]
    exact ⟨fun h => False.elim ((by decide : ¬Nat.Coprime 4 30) h),
      fun h => False.elim ((by decide : (30 : ℕ) ≠ 15)
        (d.symm.trans ((congrArg orderOf h.2).trans c)))⟩

/-- R123. W zapisie wykładniczym warunek przeciwnego znaku i warunek
iloczynu dają dokładnie dwie pary klas reszt modulo 60. -/
theorem phase_congruences (i j : ℕ) :
    (2*i)%60 = 30 ∧ (i+j)%60 = 1 ↔
      (i%60 = 45 ∧ j%60 = 16) ∨ (i%60 = 15 ∧ j%60 = 46) := by
  omega

/-- R123. Reszty rozdzielają liczniki 4 i 15, a ich suma odtwarza chwilę modulo 60. -/
theorem independent_residues (k : ℕ) :
    (16*k)%4 = 0 ∧ (16*k)%15 = k%15 ∧ (45*k)%15 = 0 ∧ (45*k)%4 = k%4 ∧
    (16*k + 45*k)%60 = k%60 ∧ (16*k)%60 = (40*k + 36*k)%60 := by
  rw [← add_mul, ← add_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.ModEq] using (show 16 ≡ 0 [MOD 4] by decide).mul_right k
  · simpa [Nat.ModEq] using (show 16 ≡ 1 [MOD 15] by decide).mul_right k
  · simpa [Nat.ModEq] using (show 45 ≡ 0 [MOD 15] by decide).mul_right k
  · simpa [Nat.ModEq] using (show 45 ≡ 1 [MOD 4] by decide).mul_right k
  · simpa [Nat.ModEq] using (show 16 + 45 ≡ 1 [MOD 60] by decide).mul_right k
  · exact (show 16 ≡ 40 + 36 [MOD 60] by decide).mul_right k

/-- R123. Próbka skanu w języku SEED. Kwadrat fazy miejsca koduje znak X,
a iloczyn fazy miejsca i k-tej potęgi fazy czasowej koduje zmianę C. -/
def readsTick (g : SeedPair → SeedPair) (u : SeedPair) (place pulse : ℂ) (k : ℕ) : Prop :=
  (blochX (g^[k] u) : ℂ) = place^2 * (blochX u : ℂ) ∧
  blochC (g^[k] u) = place * pulse^k * blochC u

/-- R123. Już pierwsza zgodna próbka o niezerowych X i C wymusza oba równania. -/
theorem scan_first {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    {u : SeedPair} (hx : blochX u ≠ 0) (hc : blochC u ≠ 0) {p s : ℂ}
    (h : readsTick g u p s 1) : p^2 = -1 ∧ p*s = phaseStep w := by
  obtain ⟨a, b⟩ := h
  obtain ⟨x, c, _⟩ := iter_read adm sel 1 u
  rw [x, pow_one, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one] at a
  rw [c, pow_one, pow_one] at b
  exact ⟨mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hx) a.symm, mul_right_cancel₀ hc b.symm⟩

/-- R123. Dla dowolnej ścieżki zgodnego skanu sklasyfikowane są czynniki
pierwszego kroku. Faza czasowa może zależeć od miejsca, czas bezwzględny
nie wynika z tej klasyfikacji. -/
theorem coprime_scan {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) {u : SeedPair} (hx : blochX u ≠ 0) (hc : blochC u ≠ 0)
    {ι : Type*} (place pulse : ι → ℂ) (path : ℕ → ι)
    (h : ∀ k, readsTick g u (place (path k)) (pulse (path k)) k) :
    let a := place (path 1)
    let b := pulse (path 1)
    orderOf a = 4 ∧
    ((a = phaseStep w^45 ∧ b = phaseStep w^16 ∧ orderOf b = 15) ∨
     (a = phaseStep w^15 ∧ b = phaseStep w^46 ∧ orderOf b = 30)) ∧
    (Nat.Coprime (orderOf a) (orderOf b) ↔ a = phaseStep w^45 ∧ b = phaseStep w^16) := by
  obtain ⟨q, eq⟩ := scan_first adm sel hx hc (h 1)
  exact phase_split per q eq

/-- R123. Dla potęg stałego kroku miejsca i stałej fazy czasowej obie pary
rzeczywiście działają we wszystkich chwilach, żadna inna nie działa. -/
theorem scan_pairs {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    (per : orderOf (phaseStep w) = 60) {u : SeedPair} (hx : blochX u ≠ 0) (hc : blochC u ≠ 0)
    (p s : ℂ) :
    (∀ k : ℕ, readsTick g u (p^k) s k) ↔
      (p = phaseStep w^45 ∧ s = phaseStep w^16) ∨ (p = phaseStep w^15 ∧ s = phaseStep w^46) := by
  rw [← phase_split_iff per]
  constructor
  · intro h
    exact scan_first adm sel hx hc (by simpa only [pow_one] using h 1)
  · rintro ⟨q, eq⟩ k
    obtain ⟨x, c, _⟩ := iter_read adm sel k u
    rw [readsTick, x, c, ← pow_mul, Nat.mul_comm k 2, pow_mul, q, ← eq, mul_pow]
    push_cast
    exact ⟨rfl, rfl⟩

end PhaseSplit

section OrbitSignature

/-- R100. Sygnatura kierunku w konwencji SEED. -/
def signature (n : ℕ) (u : SeedPair) : ℂ := (blochX u : ℂ) * blochC u ^ n

/-- R100. Współrzędne kierunku są równoważne parze odczytów X i C. -/
theorem direction_eq_iff {u v : SeedPair} :
    direction u = direction v ↔ blochX u = blochX v ∧ blochC u = blochC v := by
  constructor
  · intro h
    obtain ⟨x, y⟩ := Prod.mk.inj h
    obtain ⟨im, re⟩ := Prod.mk.inj y
    exact ⟨x, Complex.ext re im⟩
  · rintro ⟨x, c⟩
    rw [direction, direction, x, c]

/-- R100. Sygnatura nie zależy od reprezentanta kierunku. -/
theorem signature_ray (n : ℕ) {u v : SeedPair} (h : direction u = direction v) :
    signature n u = signature n v := by
  obtain ⟨x, c⟩ := direction_eq_iff.mp h
  rw [signature, signature, x, c]

/-- R100. Przy C ≠ 0 rząd kroku jest dokładnie najmniejszym dodatnim
okresem tarczy. Sam powrót w chwili m nie daje minimalności. -/
theorem order_iff_least_period {g : SeedPair → SeedPair} {w : ℝ}
    (adm : Admissible g w) (sel : ReadsF g w) {u : SeedPair} (hc : blochC u ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    orderOf (phaseStep w) = m ↔
      IsLeast {k : ℕ | 0 < k ∧ blochC (g^[k] u) = blochC u} m := by
  have back (k : ℕ) : blochC (g^[k] u) = blochC u ↔ phaseStep w ^ k = 1 := by
    rw [(iter_read adm sel k u).2.1]
    exact ⟨fun h => mul_right_cancel₀ hc (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩
  rw [orderOf_eq_iff hm]
  constructor
  · rintro ⟨e, small⟩
    refine ⟨⟨hm, (back m).mpr e⟩, ?_⟩
    intro k h
    exact le_of_not_gt (fun lt => small k lt h.1 ((back k).mp h.2))
  · intro h
    refine ⟨(back m).mp h.1.2, ?_⟩
    intro k hk pos eq
    exact hk.not_ge (h.2 ⟨pos, (back k).mpr eq⟩)

/-- R100. Na gałęzi F czynniki X i Cⁿ zmieniają znak równocześnie.
Niezmienniczość obejmuje także zerowe X lub C i dowolną normę. -/
theorem signature_tick {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (hn : 0 < n) (per : orderOf (phaseStep w) = 2*n) (u : SeedPair) (k : ℕ) :
    signature n (g^[k] u) = signature n u := by
  have step (v : SeedPair) : signature n (g v) = signature n v := by
    have x : blochX (g v) = -blochX v :=
      (congrArg Prod.fst (sel v)).trans (F_negates_blochX w v)
    have c : blochC (g v) = phaseStep w * blochC v := adm.2 v
    rw [signature, signature, x, c, mul_pow, halfway_neg hn per,
      Complex.ofReal_neg, neg_one_mul, neg_mul_neg]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', step, ih]

/-- R100. Przy ustalonym niezerowym |X| i niezerowym C sygnatura klasyfikuje
orbity kierunków. Nie zakładamy równości norm ani wyboru wspólnej fazy. -/
theorem signature_class {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (hn : 0 < n) (per : orderOf (phaseStep w) = 2*n) {u v : SeedPair}
    (hu : blochX u ≠ 0) (hc : blochC u ≠ 0) (same : blochX v^2 = blochX u^2) :
    signature n v = signature n u ↔ ∃ k : ℕ, k < 2*n ∧ direction v = direction (g^[k] u) := by
  constructor
  · intro e
    have hx : (blochX v : ℂ)^2 = (blochX u : ℂ)^2 := by exact_mod_cast same
    have hp : blochC v ^ (2*n) = blochC u ^ (2*n) := by
      have h : signature n v ^ 2 = signature n u ^ 2 := congrArg (· ^ 2) e
      rw [signature, signature, mul_pow, mul_pow, hx] at h
      rw [pow_mul', pow_mul']
      exact mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hu)) h
    have hr : (blochC v / blochC u) ^ (2*n) = 1 := by
      rw [div_pow, hp, div_self (pow_ne_zero _ hc)]
    have : NeZero (2*n) := ⟨by omega⟩
    obtain ⟨k, hk, he⟩ := (IsPrimitiveRoot.iff_orderOf.mpr per).eq_pow_of_pow_eq_one hr
    have ce : blochC v = blochC (g^[k] u) := by
      rw [(iter_read adm sel k u).2.1, he, div_mul_cancel₀ _ hc]
    refine ⟨k, hk, direction_eq_iff.mpr ⟨?_, ce⟩⟩
    have hnz : signature n v ≠ 0 := e.symm ▸
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) (pow_ne_zero n hc)
    have heq := e.trans (signature_tick adm sel hn per u k).symm
    rw [signature, signature, ← ce] at heq
    exact Complex.ofReal_injective (mul_right_cancel₀ (right_ne_zero_of_mul hnz) heq)
  · rintro ⟨k, _, h⟩
    exact (signature_ray n h).trans (signature_tick adm sel hn per u k)

/-- R79 → R100. Wspólne ekstrema wskazują gałąź F, niezerowe odczyty
i minimalny okres 2n. Ten sam n klasyfikuje wszystkie porównywane kierunki. -/
theorem signature_from_best {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (u : SeedPair) (hu : normSq u = 1) (p q : ℕ) (mx : bestReadings g u p q) :
    ∃ n : ℕ, 0 < n ∧ orderOf (phaseStep w) = 2*n ∧
      ∀ v : SeedPair, blochX v^2 = blochX u^2 →
        (signature n v = signature n u ↔
         ∃ k : ℕ, k < 2*n ∧ direction v = direction (g^[k] u)) := by
  have sel := (return_forced adm u hu p q mx).1
  obtain ⟨hx, hc, n, hn, least⟩ := live_dial_hypotheses adm u hu p q mx
  have per := (order_iff_least_period adm sel hc (by omega : 0 < 2*n)).mpr least
  exact ⟨n, hn, per, fun _ same => signature_class adm sel hn per hx hc same⟩

end OrbitSignature

section DegenerateReadings

/-- R100. Dla dodatniego n sygnatura znika dokładnie na osi lub na równiku. -/
theorem signature_zero_iff {n : ℕ} (hn : 0 < n) (u : SeedPair) :
    signature n u = 0 ↔ blochX u = 0 ∨ blochC u = 0 := by
  rw [signature, mul_eq_zero, Complex.ofReal_eq_zero, pow_eq_zero_iff hn.ne']

/-- R100. Dla C = 0 i X ≠ 0 tarcza jest stała, ale kierunek ma okres 2.
Nie jest potrzebne żadne założenie o rzędzie fazy. -/
theorem zero_clock_periods {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {u : SeedPair} (hu : blochX u ≠ 0) (hc : blochC u = 0) :
    IsLeast {k : ℕ | 0 < k ∧ blochC (g^[k] u) = blochC u} 1 ∧
    IsLeast {k : ℕ | 0 < k ∧ direction (g^[k] u) = direction u} 2 := by
  have fixed (k : ℕ) : blochC (g^[k] u) = blochC u := by
    rw [(iter_read adm sel k u).2.1, hc, mul_zero]
  refine ⟨⟨⟨by decide, fixed 1⟩, fun _ h => h.1⟩,
    ⟨by decide, direction_eq_iff.mpr ⟨?_, fixed 2⟩⟩, ?_⟩
  · rw [(iter_read adm sel 2 u).1]
    norm_num
  · intro k h
    obtain ⟨pos, e⟩ := h
    by_contra lt
    have one : k = 1 := by omega
    have a := (direction_eq_iff.mp e).1
    rw [(iter_read adm sel k u).1, one, pow_one, neg_one_mul] at a
    exact (neg_ne_self.mpr hu) a

/-- R100. Na biegunach przy tym samym X² ≠ 0 wystarczają chwile 0 i 1.
Sygnatura zerowa nadal rozpoznaje tę jedną orbitę. -/
theorem zero_clock_class {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) {n : ℕ} (hn : 0 < n) {u v : SeedPair} (hu : blochX u ≠ 0)
    (hc : blochC u = 0) (same : blochX v^2 = blochX u^2) :
    signature n v = signature n u ↔ ∃ k : ℕ, k < 2 ∧ direction v = direction (g^[k] u) := by
  have fixed (k : ℕ) : blochC (g^[k] u) = 0 := by
    rw [(iter_read adm sel k u).2.1, hc, mul_zero]
  have hv : blochX v ≠ 0 := fun h =>
    hu (sq_eq_zero_iff.mp (same.symm.trans (by rw [h]; norm_num)))
  rw [(signature_zero_iff hn u).mpr (.inr hc), signature_zero_iff hn, or_iff_right hv]
  constructor
  · intro z
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with a | a
    · exact ⟨0, by decide, direction_eq_iff.mpr ⟨a, z.trans hc.symm⟩⟩
    · refine ⟨1, by decide, direction_eq_iff.mpr ⟨?_, z.trans (fixed 1).symm⟩⟩
      rw [(iter_read adm sel 1 u).1, pow_one, neg_one_mul, a]
  · rintro ⟨k, _, e⟩
    exact (direction_eq_iff.mp e).2.trans (fixed k)

/-- R100. Na równiku X = 0 dwie jednostkowe pary mogą mieć równą sygnaturę
i niezerowe C, choć żadna chwila nie uzgadnia ich kierunków.
Świadek działa dla każdego dokładnego rzędu 2n. -/
theorem zero_axis_counterexample {g : SeedPair → SeedPair} {w : ℝ}
    (adm : Admissible g w) (sel : ReadsF g w) {n : ℕ} (hn : 0 < n)
    (per : orderOf (phaseStep w) = 2*n) :
    ∃ u v : SeedPair, normSq u = 1 ∧ normSq v = 1 ∧
      blochX u = 0 ∧ blochX v = 0 ∧ blochC u ≠ 0 ∧ blochC v ≠ 0 ∧
      signature n v = signature n u ∧ ¬ ∃ k : ℕ, direction v = direction (g^[k] u) := by
  let u : SeedPair := (1, 0)
  let t := Real.pi / (↑(4*n : ℕ) : ℝ)
  let v := Q t u
  have nu : normSq u = 1 := by simp [u, normSq]
  have xu : blochX u = 0 := by simp [u, blochX]
  have cu : blochC u = 1 := by simp [u, blochC]
  have xv : blochX v = 0 := (Q_fixes_blochX t u).trans xu
  have cv : blochC v = phaseStep t := by
    rw [show v = Q t u from rfl, Q_advances_blochC, cu, mul_one, phaseStep]
  have o : orderOf (phaseStep t) = 2*(2*n) :=
    (sampled_order (n := 4*n) (by omega)).trans (by omega)
  have nz : phaseStep t ≠ 0 := (IsPrimitiveRoot.iff_orderOf.mpr o).ne_zero (by omega)
  refine ⟨u, v, nu, (Q_preserves_normSq t u).trans nu, xu, xv,
    cu.symm ▸ one_ne_zero, cv.symm ▸ nz, ?_, ?_⟩
  · simp [signature, xu, xv]
  · rintro ⟨k, eq⟩
    have e := (direction_eq_iff.mp eq).2
    rw [cv, (iter_read adm sel k u).2.1, cu, mul_one] at e
    have bad := halfway_neg (by omega : 0 < 2*n) o
    rw [e, ← pow_mul, pow_mul', (IsPrimitiveRoot.iff_orderOf.mpr per).pow_eq_one, one_pow] at bad
    norm_num at bad

/-- R100. Dokładny rząd 12 daje powrót w chwili 24, lecz po jednym kroku
sygnatura o wykładniku 12 jest przeciwna i różna od początkowej. -/
theorem order_twelve_sign_change {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w)
    (sel : ReadsF g w) (per : orderOf (phaseStep w) = 12) {u : SeedPair}
    (hx : blochX u ≠ 0) (hc : blochC u ≠ 0) :
    phaseStep w ^ 12 = 1 ∧ phaseStep w ^ 24 = 1 ∧
    IsLeast {k : ℕ | 0 < k ∧ blochC (g^[k] u) = blochC u} 12 ∧
    direction (g^[24] u) = direction u ∧
    signature 12 (g u) = -signature 12 u ∧ signature 12 (g u) ≠ signature 12 u := by
  have a : phaseStep w ^ 12 = 1 := (IsPrimitiveRoot.iff_orderOf.mpr per).pow_eq_one
  have b : phaseStep w ^ 24 = 1 := by rw [show 24 = 12*2 by decide, pow_mul, a, one_pow]
  have x : blochX (g u) = -blochX u :=
    (congrArg Prod.fst (sel u)).trans (F_negates_blochX w u)
  have c : blochC (g u) = phaseStep w * blochC u := adm.2 u
  have flip : signature 12 (g u) = -signature 12 u := by
    rw [signature, signature, x, c, mul_pow, a, one_mul, Complex.ofReal_neg, neg_mul]
  refine ⟨a, b, (order_iff_least_period adm sel hc (by decide : 0 < 12)).mp per,
    direction_eq_iff.mpr ?_, flip, ?_⟩
  · obtain ⟨x24, c24, _⟩ := iter_read adm sel 24 u
    rw [x24, c24, b]
    norm_num
  · rw [flip, neg_ne_self]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) (pow_ne_zero _ hc)

/-- R100. Jawny znormalizowany kontrprzykład dla osłabionej hipotezy o powrocie.
Krok F(π/12) ma rząd tarczy 12, stan początkowy to (3/5, 4/5). -/
theorem return_counterexample :
    let w := Real.pi / 12
    let u : SeedPair := (3/5, 4/5)
    Admissible (F w) w ∧ ReadsF (F w) w ∧ normSq u = 1 ∧ blochX u ≠ 0 ∧ blochC u ≠ 0 ∧
    orderOf (phaseStep w) = 12 ∧ phaseStep w ^ 12 = 1 ∧ phaseStep w ^ 24 = 1 ∧
    IsLeast {k : ℕ | 0 < k ∧ blochC ((F w)^[k] u) = blochC u} 12 ∧
    direction ((F w)^[24] u) = direction u ∧
    signature 12 (F w u) = -signature 12 u ∧ signature 12 (F w u) ≠ signature 12 u := by
  intro w u
  have per : orderOf (phaseStep w) = 12 := by
    simpa [w] using sampled_order (n := 12) (by decide)
  have nu : normSq u = 1 := by norm_num [u, normSq, norm_div]
  have hx : blochX u ≠ 0 := by norm_num [u, blochX, Complex.star_def]
  have hc : blochC u ≠ 0 := by norm_num [u, blochC, Complex.star_def]
  exact ⟨admissible_F w, fun _ => rfl, nu, hx, hc, per,
    order_twelve_sign_change (admissible_F w) (fun _ => rfl) per hx hc⟩

end DegenerateReadings

section FirstInvariant

/-- R100. Część wielomianu o wykładnikach 0, …, n−1 ze współczynnikami
zależnymi w dowolny sposób od X z uwzględnieniem jego znaku. -/
def below (n : ℕ) (a : ℝ → ℕ → ℂ) (x : ℝ) (c : ℂ) : ℂ :=
  ∑ m ∈ range n, a x m * c^m

/-- R100. Rzeczywisty odczyt stopnia co najwyżej n. Osobny współczynnik b
pozwala usunąć dokładnie składnik stopnia n. Nie nakładamy regularności na a ani b. -/
def observable (n : ℕ) (a : ℝ → ℕ → ℂ) (b : ℝ → ℂ) (u : SeedPair) : ℝ :=
  (below n a (blochX u) (blochC u) + b (blochX u) * blochC u^n).re

/-- R100. Każda harmoniczna o wykładniku 0 < m < n znika w sumie po parzystych chwilach. -/
theorem no_short_mode {n : ℕ} {z : ℂ} (per : orderOf z = 2*n)
    (m : ℕ) (lo : 0 < m) (hi : m < n) :
    ∑ k ∈ range n, (z^(2*m))^k = 0 := by
  have ne : z^(2*m) ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
  rw [geom_sum_eq ne, ← pow_mul, show 2*m*n = 2*n*m by ring, pow_mul,
    (IsPrimitiveRoot.iff_orderOf.mpr per).pow_eq_one, one_pow, sub_self, zero_div]

/-- R100. Suma po parzystych chwilach pozostawia tylko wyraz stały
w części o stopniu mniejszym od n. -/
theorem short_mean {n : ℕ} {z : ℂ} (pos : 0 < n) (per : orderOf z = 2*n)
    (a : ℝ → ℕ → ℂ) (x : ℝ) (c : ℂ) :
    ∑ k ∈ range n, below n a x (z^(2*k) * c) = (n : ℂ) * a x 0 := by
  unfold below
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr pos)]
  · simp [nsmul_eq_mul]
  · intro m hm nz
    calc
      _ = (∑ k ∈ range n, (z^(2*m))^k) * (a x m * c^m) := by
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro k _
        rw [mul_pow, ← pow_mul, ← pow_mul, show 2*k*m = 2*m*k by ring]
        ring
      _ = 0 := by rw [no_short_mode per m (Nat.pos_of_ne_zero nz) (mem_range.mp hm), zero_mul]

/-- R100. Dokładna suma n próbek tej samej parzystości, bez założenia
niezmienniczości. Start od g(u) daje sumę po chwilach nieparzystych. -/
theorem even_sum {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (pos : 0 < n) (per : orderOf (phaseStep w) = 2*n)
    (a : ℝ → ℕ → ℂ) (b : ℝ → ℂ) (u : SeedPair) :
    ∑ k ∈ range n, observable n a b (g^[2*k] u) =
      (n : ℝ) * (a (blochX u) 0 + b (blochX u) * blochC u^n).re := by
  have term (k : ℕ) : observable n a b (g^[2*k] u) =
      (below n a (blochX u) (phaseStep w^(2*k) * blochC u) + b (blochX u) * blochC u^n).re := by
    obtain ⟨x, c, _⟩ := iter_read adm sel (2*k) u
    have fixX : blochX (g^[2*k] u) = blochX u := by rw [x, pow_mul]; norm_num
    have fixC : blochC (g^[2*k] u)^n = blochC u^n := by
      rw [c, mul_pow, ← pow_mul, show 2*k*n = 2*n*k by ring, pow_mul,
        (IsPrimitiveRoot.iff_orderOf.mpr per).pow_eq_one, one_pow, one_mul]
    rw [observable, fixX, fixC, c]
  simp_rw [term]
  rw [← Complex.re_sum, sum_add_distrib, short_mean pos per, sum_const,
    card_range, nsmul_eq_mul, ← mul_add, Complex.mul_re]
  simp

/-- R100. Dla odczytu stałego wzdłuż jednej orbity średnia odtwarza
wartość w chwili początkowej. Nie wymaga normalizacji. -/
theorem invariant_mean {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (pos : 0 < n) (per : orderOf (phaseStep w) = 2*n)
    (a : ℝ → ℕ → ℂ) (b : ℝ → ℂ) (u : SeedPair)
    (h : ∀ k, observable n a b (g^[k] u) = observable n a b u) :
    observable n a b u = (a (blochX u) 0 + b (blochX u) * blochC u^n).re := by
  have e := even_sum adm sel pos per a b u
  simp_rw [h] at e
  rw [sum_const, card_range, nsmul_eq_mul] at e
  exact mul_left_cancel₀ (by exact_mod_cast pos.ne' : (n : ℝ) ≠ 0) e

/-- R100. Na zbiorze jednostkowym X² = x² ≠ 0 odczyt stały wzdłuż
każdej orbity jest częścią rzeczywistą funkcji afinicznej sygnatury.
Dla X = −x zaczynamy uśrednianie o jeden krok później. -/
theorem first_invariant {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (pos : 0 < n) (per : orderOf (phaseStep w) = 2*n)
    (a : ℝ → ℕ → ℂ) (b : ℝ → ℂ) (x : ℝ) (hx : x ≠ 0)
    (inv : ∀ u, blochX u^2 = x^2 → normSq u = 1 → ∀ k,
      observable n a b (g^[k] u) = observable n a b u)
    (u : SeedPair) (hu : blochX u^2 = x^2) (hn : normSq u = 1) :
    observable n a b u = (a x 0 + (b x / (x : ℂ)) * signature n u).re := by
  have at_x (v : SeedPair) (vx : blochX v = x) (vn : normSq v = 1) :
      observable n a b v = (a x 0 + (b x / (x : ℂ)) * signature n v).re := by
    rw [invariant_mean adm sel pos per a b v (inv v (by rw [vx]) vn), signature, vx,
      ← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with e | e
  · exact at_x u e hn
  · have xg : blochX (g u) = x := by
      have h : blochX (g u) = -blochX u :=
        (congrArg Prod.fst (sel u)).trans (F_negates_blochX w u)
      rw [h, e, neg_neg]
    rw [← inv u hu hn 1, ← signature_tick adm sel pos per u 1]
    exact at_x (g u) xg ((adm.1.1 u).trans hn)

/-- R100. Po usunięciu składnika stopnia n wartość jest wspólna dla wszystkich orbit
jednostkowych o tym samym niezerowym |X|. -/
theorem lower_constant {g : SeedPair → SeedPair} {w : ℝ} (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (pos : 0 < n) (per : orderOf (phaseStep w) = 2*n)
    (a : ℝ → ℕ → ℂ) (x : ℝ) (hx : x ≠ 0)
    (inv : ∀ u, blochX u^2 = x^2 → normSq u = 1 → ∀ k,
      observable n a 0 (g^[k] u) = observable n a 0 u)
    (u : SeedPair) (hu : blochX u^2 = x^2) (hn : normSq u = 1) :
    observable n a 0 u = (a x 0).re := by
  simpa using first_invariant adm sel pos per a 0 x hx inv u hu hn

/-- R100. Równoważna postać rzeczywista. Odczyt w tej klasie jest niezmiennikiem
wtedy i tylko wtedy, gdy jest sumą stałej oraz kombinacji liniowej Re(XCⁿ) i Im(XCⁿ). -/
theorem invariant_iff_affine {g : SeedPair → SeedPair} {w : ℝ}
    (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (pos : 0 < n) (per : orderOf (phaseStep w) = 2*n)
    (a : ℝ → ℕ → ℂ) (b : ℝ → ℂ) (x : ℝ) (hx : x ≠ 0) :
    (∀ u, blochX u^2 = x^2 → normSq u = 1 → ∀ k,
      observable n a b (g^[k] u) = observable n a b u) ↔
    ∃ d r i : ℝ, ∀ u, blochX u^2 = x^2 → normSq u = 1 →
      observable n a b u = d + r * (signature n u).re + i * (signature n u).im := by
  constructor
  · intro inv
    refine ⟨(a x 0).re, (b x / (x : ℂ)).re, -(b x / (x : ℂ)).im, ?_⟩
    intro u hu hn
    rw [first_invariant adm sel pos per a b x hx inv u hu hn, Complex.add_re, Complex.mul_re]
    ring
  · rintro ⟨d, r, i, form⟩ u hu hn k
    obtain ⟨xk, _, nk⟩ := iter_read adm sel k u
    have same : blochX (g^[k] u)^2 = x^2 := by
      rw [xk, mul_pow, hu, ← pow_mul, pow_mul']
      norm_num
    rw [form _ same (nk.trans hn), form u hu hn, signature_tick adm sel pos per u k]

/-- R100. Ostrość granicy dla każdej jednostkowej pary z XC ≠ 0.
Obrót Q zachowujący X daje drugą orbitę. Jeden rzeczywisty niezmiennik
stopnia n ma na tych orbitach wartości 1 i −1. -/
theorem first_degree_attained {g : SeedPair → SeedPair} {w : ℝ}
    (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (pos : 0 < n) (per : orderOf (phaseStep w) = 2*n)
    (u : SeedPair) (hu : normSq u = 1) (hx : blochX u ≠ 0) (hc : blochC u ≠ 0) :
    ∃ b : ℝ → ℂ, (∀ v k, observable n 0 b (g^[k] v) = observable n 0 b v) ∧
      ∃ v : SeedPair, normSq v = 1 ∧ blochX v = blochX u ∧
        observable n 0 b u = 1 ∧ observable n 0 b v = -1 := by
  let b : ℝ → ℂ := fun x => (signature n u)⁻¹ * (x : ℂ)
  have eval (v : SeedPair) :
      observable n 0 b v = ((signature n u)⁻¹ * signature n v).re := by
    simp [observable, below, b, signature, mul_assoc]
  have live : signature n u ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) (pow_ne_zero _ hc)
  let t := Real.pi / (↑(2*n : ℕ) : ℝ)
  have hp : orderOf (phaseStep t) = 2*n := sampled_order (by omega)
  have opposite : signature n (Q t u) = -signature n u := by
    have c : blochC (Q t u) = phaseStep t * blochC u := Q_advances_blochC t u
    rw [signature, signature, Q_fixes_blochX, c, mul_pow, halfway_neg pos hp, neg_one_mul, mul_neg]
  refine ⟨b, ?_, Q t u, (Q_preserves_normSq t u).trans hu, Q_fixes_blochX t u, ?_, ?_⟩
  · intro v k
    rw [eval, eval, signature_tick adm sel pos per v k]
  · rw [eval, inv_mul_cancel₀ live, Complex.one_re]
  · rw [eval, opposite, mul_neg, inv_mul_cancel₀ live, Complex.neg_re, Complex.one_re]

/-- R100. Gdy X = 0, obie parzystości mają te same współczynniki.
Wówczas także harmoniczna stopnia n znika w odczycie niezmienniczym. -/
theorem zero_axis_constant {g : SeedPair → SeedPair} {w : ℝ}
    (adm : Admissible g w) (sel : ReadsF g w)
    {n : ℕ} (pos : 0 < n) (per : orderOf (phaseStep w) = 2*n)
    (a : ℝ → ℕ → ℂ) (b : ℝ → ℂ) (u : SeedPair) (hx : blochX u = 0)
    (h : ∀ k, observable n a b (g^[k] u) = observable n a b u) :
    observable n a b u = (a 0 0).re := by
  have step : observable n a b (g u) = observable n a b u := h 1
  have shifted (k : ℕ) : observable n a b (g^[k] (g u)) = observable n a b (g u) := by
    rw [← Function.iterate_succ_apply, h, step]
  have xg : blochX (g u) = 0 :=
    ((congrArg Prod.fst (sel u)).trans (F_negates_blochX w u)).trans (by rw [hx, neg_zero])
  have cg : blochC (g u) = phaseStep w * blochC u := adm.2 u
  have e := invariant_mean adm sel pos per a b u h
  have o := invariant_mean adm sel pos per a b (g u) shifted
  rw [hx, Complex.add_re] at e
  rw [step, xg, cg, mul_pow, halfway_neg pos per, neg_one_mul, mul_neg,
    Complex.add_re, Complex.neg_re] at o
  linarith

end FirstInvariant

end SeedCore.L1_PhaseSplitAndPeriodSignature
end

/-! ## Kontrola aksjomatów -/

#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.halfway_neg
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.iter_read
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.quarter_factors
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.fourth_factors
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.sixty_factors
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.phase_split_iff
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.phase_split
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.phase_congruences
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.independent_residues
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.readsTick
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.scan_first
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.coprime_scan
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.scan_pairs
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.signature
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.direction_eq_iff
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.signature_ray
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.order_iff_least_period
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.signature_tick
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.signature_class
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.signature_from_best
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.signature_zero_iff
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.zero_clock_periods
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.zero_clock_class
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.zero_axis_counterexample
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.order_twelve_sign_change
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.return_counterexample
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.below
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.observable
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.no_short_mode
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.short_mean
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.even_sum
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.invariant_mean
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.first_invariant
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.lower_constant
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.invariant_iff_affine
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.first_degree_attained
#print axioms SeedCore.L1_PhaseSplitAndPeriodSignature.zero_axis_constant
