import SeedCore.L1_GeometricExtremaToClock
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.RelIso.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Fala 31A · L1 · Zegar, próbkowanie, wymiar i geometria osi

## Obiegi, próbkowanie, zmiana współrzędnych i wymiar zdarzenia

Okres tarczy C odróżniamy od okresu jej reprezentanta w parach amplitud.
Wymiar dziedziny lokalnej mapy jest wnioskiem warunkowym.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.L1_AxisSamplingAndDimension

open SeedCore.L0_Seed
open SeedCore.L0_RayActionAndPhaseSymmetry (iterate_Q)
open SeedCore.L1_Clock12_60 (phaseStep crt60RingEquiv)
open SeedCore.L1_GeometricExtremaToClock (sampled_order)
open SeedCore.L1_GeometricExtremaToClock.Channels (Factors Primary beam primary_iff splitClock)

/-! ## R11. Rzeczywiste chwile i dyskretna podgrupa powrotów -/

/-- R11. Reszta należy do przedziału półotwartego dokładnie dla ilorazu
całkowitego otrzymanego przez podłogę, również przy ujemnym czasie. -/
theorem turns_floor_iff (x : ℝ) {T : ℝ} (hT : 0 < T) (k : ℤ) :
    0 ≤ x - k * T ∧ x - k * T < T ↔ ⌊x / T⌋ = k := by
  rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT, add_mul, one_mul]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

/-- R11. Przy dodatnim T istnieje dokładnie jedna para złożona z liczby
pełnych obiegów i reszty. Sam podział nie zapewnia pamięci licznika. -/
theorem full_turns_remainder (x : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃! p : ℤ × ℝ, x = p.1 * T + p.2 ∧ 0 ≤ p.2 ∧ p.2 < T := by
  refine ⟨(⌊x / T⌋, x - ⌊x / T⌋ * T), ⟨?_, (turns_floor_iff x hT _).mpr rfl⟩, ?_⟩
  · dsimp only
    ring
  · rintro ⟨k, r⟩ ⟨he, hl, hu⟩
    change x = k * T + r at he
    have hr : r = x - k * T := by linarith
    have hk := (turns_floor_iff x hT k).mp (hr ▸ And.intro hl hu)
    exact Prod.ext hk.symm (by dsimp only; rw [hk]; exact hr)

/-- R11. Jeżeli T jest najmniejszym dodatnim powrotem, to powroty
w obie strony są dokładnie całkowitymi wielokrotnościami T. -/
theorem return_time_iff (H : AddSubgroup ℝ) {T : ℝ}
    (ht : IsLeast {x : ℝ | x ∈ H ∧ 0 < x} T) (x : ℝ) :
    x ∈ H ↔ ∃ k : ℤ, x = k * T := by
  have hm (k : ℤ) : (k : ℝ) * T ∈ H := by
    rw [← zsmul_eq_mul]
    exact H.zsmul_mem ht.1.1 k
  constructor
  · intro hx
    refine ⟨⌊x / T⌋, sub_eq_zero.mp ?_⟩
    obtain ⟨hl, hu⟩ := (turns_floor_iff x ht.1.2 _).mpr rfl
    exact hl.eq_or_lt.resolve_right (fun hp => hu.not_ge (ht.2 ⟨H.sub_mem hx (hm _), hp⟩))
      |>.symm
  · rintro ⟨k, rfl⟩
    exact hm k

/-- R11. Dla T dodatniego minimalność powrotu jest równoważna
równości całej podgrupy z grupą generowaną przez T. -/
theorem least_return_iff_zmultiples (H : AddSubgroup ℝ) {T : ℝ} (hT : 0 < T) :
    IsLeast {x : ℝ | x ∈ H ∧ 0 < x} T ↔ H = AddSubgroup.zmultiples T := by
  constructor
  · intro ht
    ext x
    rw [return_time_iff H ht, AddSubgroup.mem_zmultiples_iff]
    simp only [zsmul_eq_mul, eq_comm]
  · rintro rfl
    refine ⟨⟨AddSubgroup.mem_zmultiples T, hT⟩, ?_⟩
    rintro x ⟨hx, hpos⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [zsmul_eq_mul] at hpos ⊢
    have hk : (0 : ℤ) < k := by
      exact_mod_cast pos_of_mul_pos_left hpos hT.le
    exact le_mul_of_one_le_left hT.le (by exact_mod_cast (show 1 ≤ k by omega))

/-! ## R13. Te same pary amplitud przy różnych okresach wskazówki -/

/-- R13. Sygnał to pełna para amplitud po j krokach Q ze stanu (1,0).
Przy kroku π/n liczba n opisuje okres wskazówki C. -/
def sampleState (w : ℝ) (j : ℕ) : SeedPair := (Q w)^[j] (1, 0)

/-- R13. Wskazówka wybranego sygnału startuje w 1 i po każdym kroku
mnoży się przez kanoniczny czynnik fazowy. -/
theorem sample_dial_formula (w : ℝ) (j : ℕ) :
    blochC (sampleState w j) = phaseStep w ^ j := by
  induction j with
  | zero => simp [sampleState, blochC]
  | succ j ih =>
    rw [show sampleState w (j + 1) = Q w (sampleState w j) from
      Function.iterate_succ_apply' _ _ _, Q_advances_blochC, ih]
    exact (pow_succ' (phaseStep w) j).symm

/-- R13. Dla n dodatniego podzielność przez n jest konieczna i wystarczająca
do powrotu C. Nie jest to założenie o okresie amplitud. -/
theorem sample_dial_return_iff {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    blochC (sampleState (Real.pi / n) j) = blochC (sampleState (Real.pi / n) 0) ↔ n ∣ j := by
  rw [sample_dial_formula, sample_dial_formula, pow_zero, ← orderOf_dvd_iff_pow_eq_one,
    sampled_order hn]

/-- R13. Po n krokach para ma przeciwny znak, chociaż C wraca. -/
theorem sample_half_turn {n : ℕ} (hn : n ≠ 0) :
    sampleState (Real.pi / n) n = (-1, 0) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [sampleState, iterate_Q, mul_div_cancel₀ _ hn']
  simp [Q]

/-- R13. Każde przesunięcie o n kroków odwraca znak reprezentanta. -/
theorem sample_period_shift {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    sampleState (Real.pi / n) (j + n) = -sampleState (Real.pi / n) j := by
  have hs := sample_half_turn hn
  unfold sampleState at hs ⊢
  rw [Function.iterate_add_apply, hs, iterate_Q, iterate_Q]
  simp [Q]

/-- R13. Dokładne powroty pełnej pary następują co 2n kroków.
W liczeniu kanałów wskazówki poniżej używamy jej własnego okresu n. -/
theorem sample_pair_return_iff {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    sampleState (Real.pi / n) j = sampleState (Real.pi / n) 0 ↔ 2 * n ∣ j := by
  have full (q : ℕ) :
      sampleState (Real.pi / n) (2 * n * q) = sampleState (Real.pi / n) 0 := by
    induction q with
    | zero => rw [mul_zero]
    | succ q ih =>
      rw [show 2 * n * (q + 1) = 2 * n * q + n + n by ring,
        sample_period_shift hn, sample_period_shift hn, neg_neg, ih]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := (sample_dial_return_iff hn j).mp (congrArg blochC h)
    rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q, by ring⟩
    · rw [show n * (2 * q + 1) = 2 * n * q + n by ring, sample_period_shift hn, full] at h
      norm_num [sampleState] at h
  · rintro ⟨q, rfl⟩
    exact full q

/-- R13. Co k-ty stan dla kąta π/(kn) jest równy odpowiedniemu stanowi
dla kąta π/n. Równość zachodzi dla każdego dodatniego k, każdego stanu
początkowego i każdej chwili, bez ilorazu przez fazę. -/
theorem resampled_Q {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k) (j : ℕ) (u : SeedPair) :
    (Q (Real.pi / (k * n : ℕ)))^[k * j] u = (Q (Real.pi / n))^[j] u := by
  rw [iterate_Q, iterate_Q]
  have e : ((k * j : ℕ) : ℝ) * (Real.pi / (k * n : ℕ)) = j * (Real.pi / n) := by
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  rw [e]

/-- R13. Minimalne niezerowe idempotenty z klasyfikacji SEED są
równoliczne ze zbiorem różnych dzielników pierwszych okresu. -/
theorem primary_count {n : ℕ} (hn : n ≠ 0) :
    Nat.card {e : ZMod n // Primary e} = n.primeFactors.card := by
  let select : Factors n → {e : ZMod n // Primary e} :=
    fun p => ⟨beam hn p, (primary_iff hn _).mpr ⟨p, rfl⟩⟩
  have hs : Function.Surjective select := by
    rintro ⟨e, he⟩
    obtain ⟨p, hp⟩ := (primary_iff hn e).mp he
    exact ⟨p, Subtype.ext hp⟩
  have hi : Function.Injective select := by
    intro p q hpq
    have eq : beam hn p = beam hn q := congrArg Subtype.val hpq
    by_contra hne
    have hz : beam hn p * beam hn q = 0 := by
      apply (splitClock hn).injective
      rw [map_mul, map_zero]
      funext i
      simp only [beam, RingEquiv.apply_symm_apply, Pi.mul_apply, Pi.zero_apply]
      by_cases h : i = p
      · subst i
        simp [hne]
      · simp [h]
    have hp : Primary (beam hn p) := (select p).property
    rw [← eq, hp.2.1] at hz
    exact hp.1 hz
  rw [← Nat.card_congr (Equiv.ofBijective select ⟨hi, hs⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- R13. Każda zadana liczba pierwsza p spoza rozkładu n dodaje
dokładnie jeden różny czynnik, niewidoczny w próbkach co p kroków. -/
theorem hidden_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hnew : ¬ p ∣ n) :
    (∀ j, sampleState (Real.pi / (p * n : ℕ)) (p * j) = sampleState (Real.pi / n) j) ∧
    (p * n).primeFactors.card = n.primeFactors.card + 1 := by
  refine ⟨fun j => resampled_Q hn hp.pos j (1, 0), ?_⟩
  have hnot : p ∉ n.primeFactors := fun h => hnew (Nat.mem_primeFactors.mp h).2.1
  rw [Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors, Finset.singleton_union,
    Finset.card_insert_of_notMem hnot]

/-- R13. Dla dowolnego okresu tarczy n > 0 i dowolnego przyrostu r
istnieje dodatni krok próbkowania dający ten sam ciąg pełnych par,
przy dokładnie r dodatkowych różnych czynnikach pierwszych. -/
theorem hidden_prime_factors {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    ∃ k : ℕ, 0 < k ∧
      (∀ j, sampleState (Real.pi / (k * n : ℕ)) (k * j) = sampleState (Real.pi / n) j) ∧
      (k * n).primeFactors.card = n.primeFactors.card + r := by
  induction r with
  | zero => exact ⟨1, Nat.one_pos, by simp⟩
  | succ r ih =>
    obtain ⟨k, hk, _, hc⟩ := ih
    obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (k * n + 1)
    have hkn := Nat.mul_pos hk (Nat.pos_of_ne_zero hn)
    have hnew : ¬ p ∣ k * n := fun h => (Nat.not_lt_of_le (Nat.le_of_dvd hkn h)) hlarge
    refine ⟨p * k, Nat.mul_pos hp.pos hk,
      fun j => resampled_Q hn (Nat.mul_pos hp.pos hk) j (1, 0), ?_⟩
    rw [mul_assoc, (hidden_prime hkn.ne' hp hnew).2, hc, Nat.add_assoc]

/-- R13. Ten sam dowolny przyrost dotyczy liczby minimalnych
idempotentów CRT z v3.0. Kierunki są kanałami zegara. -/
theorem arbitrary_hidden_directions {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    ∃ k : ℕ, 0 < k ∧
      (∀ j, sampleState (Real.pi / (k * n : ℕ)) (k * j) = sampleState (Real.pi / n) j) ∧
      Nat.card {e : ZMod (k * n) // Primary e} = Nat.card {e : ZMod n // Primary e} + r := by
  obtain ⟨k, hk, hs, hc⟩ := hidden_prime_factors hn r
  exact ⟨k, hk, hs, by rw [primary_count (mul_ne_zero hk.ne' hn), primary_count hn, hc]⟩

/-- R13. Bez znajomości kroku próbkowania nawet cały nieskończony
ciąg par zespolonych nie pozwala odtworzyć liczby kanałów zegara. -/
theorem no_unclocked_decoder :
    ¬ ∃ decode : (ℕ → SeedPair) → ℕ, ∀ n k : ℕ, 0 < n → 0 < k →
      decode (fun j => sampleState (Real.pi / (k * n : ℕ)) (k * j)) =
        Nat.card {e : ZMod (k * n) // Primary e} := by
  rintro ⟨decode, hd⟩
  obtain ⟨k, hk, hs, hc⟩ := arbitrary_hidden_directions (n := 12) (by decide) 1
  have hu := hd 12 1 (by decide) Nat.one_pos
  simp only [one_mul] at hu
  have hv := hd 12 k (by decide) hk
  rw [funext hs, hu, hc] at hv
  exact (Nat.ne_of_lt (Nat.lt_succ_self _)) hv

/-- R13. Wprost w języku arytmetycznym również liczba różnych czynników
pierwszych pełnego okresu tarczy nie jest funkcją samych próbek. -/
theorem no_unclocked_factor_decoder :
    ¬ ∃ decode : (ℕ → SeedPair) → ℕ, ∀ n k : ℕ, 0 < n → 0 < k →
      decode (fun j => sampleState (Real.pi / (k * n : ℕ)) (k * j)) =
        (k * n).primeFactors.card := by
  rintro ⟨decode, hd⟩
  apply no_unclocked_decoder
  refine ⟨decode, fun n k hn hk => ?_⟩
  rw [hd n k hn hk, primary_count (Nat.mul_pos hk hn).ne']

/-! ## R16. Dwa oznakowane grafy na jednej tarczy o 60 chwilach -/

/-- R16. Rachunki modulo 60 wyznaczające zmianę współrzędnych.
Zegar jednostkowy nie jest zachowany. Skok 36 różni się od obu zwrotów 12. -/
theorem chart_60 :
    (47 * 23 : ZMod 60) = 1 ∧ (47 * 40 : ZMod 60) = 20 ∧
    (47 * 45 : ZMod 60) = 15 ∧ (47 * 36 : ZMod 60) = 12 ∧
    (47 * 1 : ZMod 60) ≠ 1 ∧ (36 : ZMod 60) ≠ 12 ∧ (36 : ZMod 60) ≠ -12 := by
  decide

/-- R16. Dodatnie kroki po jednej współrzędnej CRT w kolejności 3, 4, 5. -/
def crtJump60 : Fin 3 → ZMod 60 := ![40, 45, 36]

/-- R16. Skoki geometryczne 60/3, 60/4 i 60/5 na tych samych etykietach. -/
def geometricJump60 (i : Fin 3) : ZMod 60 := ↑(60 / ![3, 4, 5] i : ℕ)

/-- R16. Skoki 40, 45 i 36 to trzy wektory współrzędnych
w kanonicznym izomorfizmie CRT z v3.0. -/
theorem crtJump60_coordinates :
    crt60RingEquiv (crtJump60 0) = (1, 0, 0) ∧
    crt60RingEquiv (crtJump60 1) = (0, 1, 0) ∧
    crt60RingEquiv (crtJump60 2) = (0, 0, 1) := by
  change crt60RingEquiv 40 = (1, 0, 0) ∧ crt60RingEquiv 45 = (0, 1, 0) ∧
    crt60RingEquiv 36 = (0, 0, 1)
  rw [map_ofNat, map_ofNat, map_ofNat]
  decide

/-- R16. Właśnie trzy podane skoki CRT wyczerpują minimalne niezerowe
idempotenty z definicji kanałów SEED. Sprawdzenie obejmuje każdy element
pierścienia i wszystkie jego potencjalne podprojekcje. -/
theorem axes60 : ∀ e : ZMod 60, Primary e ↔ ∃ i, crtJump60 i = e := by
  unfold Primary
  decide +kernel

/-- R16. Zmiana współrzędnych j ↦ 47j i jej odwrotność j ↦ 23j. -/
def chart60Equiv : ZMod 60 ≃+ ZMod 60 where
  toFun j := 47 * j
  invFun j := 23 * j
  left_inv j := by
    dsimp only
    rw [← mul_assoc, mul_comm (23 : ZMod 60), chart_60.1, one_mul]
  right_inv j := by
    dsimp only
    rw [← mul_assoc, chart_60.1, one_mul]
  map_add' _ _ := mul_add _ _ _

/-- R16. Każdy z trzech oznakowanych generatorów przechodzi w odpowiadający
mu skok geometryczny. -/
theorem chart60_jump : ∀ i, chart60Equiv (crtJump60 i) = geometricJump60 i := by
  decide

/-- R16. Krawędź skierowana o ustalonej etykiecie w grafie przesunięć. -/
def jumpEdge60 (jump : Fin 3 → ZMod 60) (i : Fin 3) (x y : ZMod 60) : Prop :=
  y = x + jump i

/-- R16. Dla dowolnych dwóch chwil i dowolnej etykiety zachodzi równoważność
krawędzi. Obejmuje wszystkie 60 reszt w każdym z obu argumentów. -/
theorem chart60_edge_iff (i : Fin 3) (x y : ZMod 60) :
    jumpEdge60 geometricJump60 i (chart60Equiv x) (chart60Equiv y) ↔
      jumpEdge60 crtJump60 i x y := by
  unfold jumpEdge60
  rw [← chart60_jump, ← map_add, chart60Equiv.injective.eq_iff]

/-- R16. Izomorfizm grafów dla każdej etykiety ma to samo odwzorowanie
wierzchołków, niezależne od etykiety. -/
def chart60GraphIso (i : Fin 3) : jumpEdge60 crtJump60 i ≃r jumpEdge60 geometricJump60 i where
  toEquiv := chart60Equiv.toEquiv
  map_rel_iff' := chart60_edge_iff i _ _

/-- R16. Mnożenie przez 23 jawnie przenosi krawędzie z powrotem do CRT. -/
theorem chart60_inverse_edge_iff (i : Fin 3) (x y : ZMod 60) :
    jumpEdge60 crtJump60 i (23 * x) (23 * y) ↔ jumpEdge60 geometricJump60 i x y :=
  (chart60GraphIso i).symm.map_rel_iff

/-- R16. Po dopuszczeniu obu zwrotów i pominięciu etykiety ta sama
bijekcja zachowuje i odzwierciedla sąsiedztwo. -/
theorem chart60_neighbors_iff (x y : ZMod 60) :
    (∃ i, jumpEdge60 geometricJump60 i (47 * x) (47 * y) ∨
      jumpEdge60 geometricJump60 i (47 * y) (47 * x)) ↔
    (∃ i, jumpEdge60 crtJump60 i x y ∨ jumpEdge60 crtJump60 i y x) :=
  exists_congr fun i => or_congr (chart60_edge_iff i x y) (chart60_edge_iff i y x)

/-! ## R20. Lokalne warunki na mapę obserwacji w zerze -/

section Event

open Filter Asymptotics
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- R20. Oddzielenie liniowe w otoczeniu zera. Odległość dwóch bliskich
zeru wejść jest ograniczona przez stałą razy odległość ich odczytów. -/
def Separated (f : E → F) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ p : E × E in 𝓝 (0, 0),
    ‖p.1 - p.2‖ ≤ K * ‖f p.1 - f p.2‖

/-- R20. Każda dostatecznie mała poprawka odczytu jest osiągalna
przy koszcie w dziedzinie co najwyżej liniowym w jej normie. -/
def Accessible (f : E → F) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 (0 : F), ∃ x, f x = y ∧ ‖x‖ ≤ K * ‖y‖

variable {f : E → F}

/-- R20. Oddzielenie par daje w szczególności kontrolę względem początku. -/
theorem separated_origin_bound (h0 : f 0 = 0) (s : Separated f) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 0, ‖x‖ ≤ K * ‖f x‖ := by
  obtain ⟨K, hK, hs⟩ := s
  refine ⟨K, hK, ?_⟩
  have ht : Tendsto (fun x : E => (x, (0 : E))) (𝓝 0) (𝓝 (0, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  simpa only [h0, sub_zero] using ht.eventually hs

/-- R20. Przy oddzieleniu dostępność jest równoważna temu, że obraz
każdego otoczenia zera jest otoczeniem zera. W tej postaci warunek
nie zawiera stałej kosztu i nadal nie wymaga pochodnej. -/
theorem accessible_iff_image_nhds (h0 : f 0 = 0) (s : Separated f) :
    Accessible f ↔ ∀ U ∈ 𝓝 (0 : E), f '' U ∈ 𝓝 (0 : F) := by
  constructor
  · rintro ⟨K, hK, hb⟩ U hU
    obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.mp hU
    show ∀ᶠ y in 𝓝 (0 : F), y ∈ f '' U
    filter_upwards [hb, Metric.ball_mem_nhds (0 : F) (div_pos hδ hK)] with y hy hy'
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀' hK] at hy'
    obtain ⟨x, he, hx⟩ := hy
    exact ⟨x, hu (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hx.trans_lt hy')), he⟩
  · intro him
    obtain ⟨K, hK, bound⟩ := separated_origin_bound h0 s
    refine ⟨K, hK, ?_⟩
    filter_upwards [him {x | ‖x‖ ≤ K * ‖f x‖} bound] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, rfl, hx⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {L : E →L[ℝ] F}

/-- R20. Mapa liniowa będąca w zerze resztą rzędu wyższego niż liniowy
znika na całej dziedzinie, z jednoznaczności pochodnej. -/
theorem event_linear_vanishes (A : E →L[ℝ] F)
    (h : (fun x => A x) =o[𝓝 0] fun x => x) : A = 0 := by
  apply (A.hasFDerivAt (x := 0)).unique
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero_add, map_zero, sub_zero, zero_apply] using h

/-- R20. Wystarcza nawet jednostronna kontrola względem początku.
Na jądrze pochodnej zanika wyraz liniowy, więc zanika też włożenie jądra. -/
theorem event_injective_of_bound (h : HasFDerivAt f L 0) (h0 : f 0 = 0)
    {K : ℝ} (hK : 0 < K) (bound : ∀ᶠ x in 𝓝 0, ‖x‖ ≤ K * ‖f x‖) :
    Function.Injective L := by
  let i := L.ker.subtypeL
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [map_zero] using i.continuous.tendsto 0
  have small : (fun x => i x) =o[𝓝 0] fun x => x := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    have he := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).def (div_pos hε hK)
    filter_upwards [hi.eventually bound, hi.eventually he] with x hx hx'
    have hker : L (i x) = 0 := x.property
    simp only [zero_add, h0, sub_zero, hker] at hx'
    calc
      ‖i x‖ ≤ K * ‖f (i x)‖ := hx
      _ ≤ K * (ε / K * ‖i x‖) := mul_le_mul_of_nonneg_left hx' hK.le
      _ = ε * ‖x‖ := by rw [← mul_assoc, mul_div_cancel₀ _ hK.ne']; rfl
  have hz := event_linear_vanishes i small
  intro x y heq
  have hxy : x - y ∈ L.ker := by
    change L (x - y) = 0
    rw [map_sub, heq, sub_self]
  exact sub_eq_zero.mp (show i ⟨x - y, hxy⟩ = 0 by rw [hz]; rfl)

/-- R20. Lokalne oddzielenie i zwykła różniczkowalność w zerze
wykluczają niezerowe jądro pochodnej. -/
theorem separated_deriv_injective (h : HasFDerivAt f L 0) (h0 : f 0 = 0)
    (s : Separated f) : Function.Injective L := by
  obtain ⟨_, hK, bound⟩ := separated_origin_bound h0 s
  exact event_injective_of_bound h h0 hK bound

/-- R20. Dostępność wyklucza brakujące kierunki w obrazie pochodnej.
Po przejściu do ilorazu przez ten domknięty obraz pozostałaby tylko
reszta wyższego rzędu, co wymusza zerowanie projekcji ilorazowej. -/
theorem accessible_deriv_surjective [FiniteDimensional ℝ E]
    (h : HasFDerivAt f L 0) (h0 : f 0 = 0) (b : Accessible f) :
    Function.Surjective L := by
  obtain ⟨K, hK, hb⟩ := b
  let V := L.range
  have : IsClosed (V : Set F) := V.isClosed_of_finiteDimensional
  let P := V.mkQL
  have small : (fun y => P y) =o[𝓝 0] fun y => y := by
    refine isLittleO_iff.mpr fun ε hε => ?_
    have he := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).def (div_pos hε hK)
    obtain ⟨δ, hδ, heδ⟩ := Metric.eventually_nhds_iff.mp he
    have hnear : ∀ᶠ y in 𝓝 (0 : F), K * ‖y‖ < δ := by
      refine Metric.eventually_nhds_iff.mpr ⟨δ / K, div_pos hδ hK, ?_⟩
      intro y hy
      rw [dist_zero_right, lt_div_iff₀' hK] at hy
      exact hy
    filter_upwards [hb, hnear] with y hy hy'
    obtain ⟨x, rfl, hx⟩ := hy
    have he' := heδ (show dist x 0 < δ by rw [dist_zero_right]; exact hx.trans_lt hy')
    simp only [zero_add, h0, sub_zero] at he'
    have hx0 : P (L x) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr ⟨x, rfl⟩
    calc
      ‖P (f x)‖ = ‖P (f x - L x)‖ := by rw [map_sub, hx0, sub_zero]
      _ ≤ ‖f x - L x‖ := Submodule.Quotient.norm_mk_le V _
      _ ≤ ε / K * ‖x‖ := he'
      _ ≤ ε / K * (K * ‖f x‖) := mul_le_mul_of_nonneg_left hx (div_pos hε hK).le
      _ = ε * ‖f x‖ := by rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
  have hz := event_linear_vanishes P small
  intro y
  show y ∈ V
  exact (Submodule.Quotient.mk_eq_zero V).mp (show P y = 0 by rw [hz]; rfl)

/-- R20. Dla skończenie wymiarowej dziedziny oba lokalne warunki
przy zwykłej różniczkowalności w zerze dają bijekcję pochodnej. -/
theorem regular_deriv_bijective [FiniteDimensional ℝ E]
    (h : HasFDerivAt f L 0) (h0 : f 0 = 0) (s : Separated f) (b : Accessible f) :
    Function.Bijective L :=
  ⟨separated_deriv_injective h h0 s, accessible_deriv_surjective h h0 b⟩

/-- R20. Kierunek odwrotny wymaga tutaj ścisłej różniczkowalności.
Lokalna odwrotność ma oszacowanie Lipschitza, które daje równocześnie
oddzielenie par wejść i koszt realizacji małych poprawek. -/
theorem regular_iff [FiniteDimensional ℝ E] (h : HasStrictFDerivAt f L 0) (h0 : f 0 = 0) :
    (Separated f ∧ Accessible f) ↔ Function.Bijective L := by
  constructor
  · exact fun ⟨s, b⟩ => regular_deriv_bijective h.hasFDerivAt h0 s b
  intro hb
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have he : HasStrictFDerivAt f (e : E →L[ℝ] F) 0 := h
  let g := he.localInverse f e 0
  have hleft : ∀ᶠ x in 𝓝 0, g (f x) = x := he.eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 0, f (g y) = y := by
    simpa only [h0] using he.eventually_right_inverse
  have hg0 : g 0 = 0 := by simpa only [h0] using hleft.self_of_nhds
  have hg : HasStrictFDerivAt g (e.symm : F →L[ℝ] E) 0 := by
    simpa only [h0] using he.to_localInverse
  obtain ⟨K, hK, hbound⟩ := hg.isBigO_sub.exists_pos
  constructor
  · refine ⟨K, hK, ?_⟩
    have hf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h0] using h.continuousAt.tendsto
    have ht : Tendsto (Prod.fst : E × E → E) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.tendsto _
    have hu : Tendsto (Prod.snd : E × E → E) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.tendsto _
    have hp := (hf.comp ht).prodMk_nhds (hf.comp hu)
    filter_upwards [hp.eventually hbound.bound, ht.eventually hleft, hu.eventually hleft]
      with p hpair hx hy
    simpa only [Function.comp_apply, hx, hy] using hpair
  · refine ⟨K, hK, ?_⟩
    have ht : Tendsto (fun y : F => (y, (0 : F))) (𝓝 0) (𝓝 (0, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hright, ht.eventually hbound.bound] with y hy hy'
    exact ⟨g y, hy, by simpa only [hg0, sub_zero] using hy'⟩

end Event

/-- R20. Zakładamy jedną rzeczywistą współrzędną czasu i rzeczywiste
współrzędne przestrzenne indeksowane przez ι. -/
abbrev SpaceTime (ι : Type*) := ℝ × (ι → ℝ)

/-- R20. Wymiar rzeczywisty dziedziny z wyróżnionym czasem. -/
theorem spaceTime_finrank (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (SpaceTime ι) = 1 + Fintype.card ι := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi]

/-- R20. Kanoniczna para amplitud zespolonych ma cztery wymiary rzeczywiste. -/
theorem seedPair_finrank : Module.finrank ℝ SeedPair = 4 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

/-- R20. Dla regularnej mapy w zerze wymiar jej dziedziny wynosi cztery.
Po wyróżnieniu jednego czasu zostają trzy niezależne współrzędne.
Jest to wynik o przyjętej mapie, bez wniosku o wymiarze fizycznej czasoprzestrzeni. -/
theorem two_amplitudes {ι : Type*} [Fintype ι] {u : SpaceTime ι → SeedPair}
    {D : SpaceTime ι →L[ℝ] SeedPair} (h : HasFDerivAt u D 0) (h0 : u 0 = 0)
    (s : Separated u) (b : Accessible u) : Fintype.card ι = 3 := by
  have hb := regular_deriv_bijective h h0 s b
  have hd := (LinearEquiv.ofBijective D.toLinearMap hb).finrank_eq
  rw [spaceTime_finrank, seedPair_finrank] at hd
  omega

open SeedCore.L1_GeometricExtremaToClock.Channels
  (Complete side axes_forced oriented_iff shortest_oriented)

/-- R20. Gdy współrzędne regularnej mapy są także etykietami pełnego
rozkładu cyklu, a każdy kanał rozróżnia zwroty, wynik o trzech kierunkach
daje trzy czynniki pierwsze i dolne ograniczenie okresu przez 60. -/
theorem oriented_period {n : ℕ} (hn : n ≠ 0) {ι : Type} [Fintype ι]
    {A : ι → Type} {a : ∀ i, ZMod n → A i} (c : Complete a)
    (orient : ∀ p : Factors n, 2 < side p)
    {u : SpaceTime ι → SeedPair} {D : SpaceTime ι →L[ℝ] SeedPair}
    (h : HasFDerivAt u D 0) (h0 : u 0 = 0) (s : Separated u) (b : Accessible u) :
    Fintype.card (Factors n) = 3 ∧ 60 ≤ n := by
  have h3 := two_amplitudes h h0 s b
  refine ⟨?_, shortest_oriented hn c h3 (fun i => (oriented_iff hn c i).mpr (orient _))⟩
  rw [Fintype.card_coe, ← axes_forced hn c, h3]

/-!
## R17–R19 i R73. Minimalny krok, druga różnica i odczyt fazy

Czas na cyklu oznaczamy przez `ZMod n`. Etykiety i selektory CRT pochodzą z R14.
Mierzymy interwał rzeczywistych iterat kroku `Q (π/n)`, z dowolnej chwili startowej.
Dodatni zwrot odpowiada dodatniemu przyrostowi argumentu zespolonego `blochC`.
Nie zakładamy normalizacji pary ani związku wartości własnej z masą.
-/

open SeedCore.L0_Seed SeedCore.L0_RayActionAndPhaseSymmetry SeedCore.L1_Clock12_60
open SeedCore.L1_GeometricExtremaToClock SeedCore.L1_GeometricExtremaToClock.Channels
open Real

variable {n m : ℕ}

/-! ### Faza i kwadrat cięciwy na cyklu -/

/-- R17. Mnożnik wskazówki dla przesunięcia o klasę `x` modulo `n`. -/
def cyclePhase (x : ZMod n) : ℂ := phaseStep (π / n) ^ x.val

/-- R17. Kwadrat cięciwy na okręgu jednostkowym, przed uwzględnieniem promienia. -/
def cycleDistance (x : ZMod n) : ℝ := ‖cyclePhase x - 1‖ ^ 2

/-- R18. Kandydat na lukę drugiej różnicy na cyklu długości `m`. -/
def cycleGap (m : ℕ) : ℝ := 4 * sin (π / m) ^ 2

theorem axisRot_exp (t : ℝ) : rot t = Complex.exp (t * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold rot
  ring

/-- R17. Konwencja fazy SEED podwaja kąt kroku Q w odczycie wskazówki. -/
theorem phaseStep_pow_rot (w : ℝ) (k : ℕ) :
    phaseStep w ^ k = rot (2 * (k * w)) := by
  rw [phaseStep, axisRot_exp, axisRot_exp, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem cyclePhase_zero (n : ℕ) : cyclePhase (0 : ZMod n) = 1 := by
  rw [cyclePhase, ZMod.val_zero, pow_zero]

/-- R17. Faza zależy tylko od klasy czasu dzięki dokładnemu rzędowi kroku. -/
theorem cyclePhase_natCast (hn : n ≠ 0) (k : ℕ) :
    cyclePhase (k : ZMod n) = phaseStep (π / n) ^ k := by
  rw [cyclePhase, ZMod.val_natCast]
  simpa only [sampled_order hn] using pow_mod_orderOf (phaseStep (π / n)) k

theorem cyclePhase_add (hn : n ≠ 0) (x y : ZMod n) :
    cyclePhase (x + y) = cyclePhase x * cyclePhase y := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨l, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [← Nat.cast_add, cyclePhase_natCast hn, cyclePhase_natCast hn, cyclePhase_natCast hn, pow_add]

theorem cyclePhase_norm (x : ZMod n) : ‖cyclePhase x‖ = 1 := by
  rw [cyclePhase, phaseStep_pow_rot, axisRot_exp, Complex.norm_exp_ofReal_mul_I]

theorem cyclePhase_neg (hn : n ≠ 0) (x : ZMod n) :
    cyclePhase (-x) = starRingEnd ℂ (cyclePhase x) := by
  have hz : cyclePhase x ≠ 0 := norm_ne_zero_iff.mp (by rw [cyclePhase_norm]; exact one_ne_zero)
  apply mul_left_cancel₀ hz
  rw [← cyclePhase_add hn, add_neg_cancel, cyclePhase_zero, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, cyclePhase_norm, one_pow, Complex.ofReal_one]

theorem cyclePhase_eq_one (hn : n ≠ 0) (x : ZMod n) :
    cyclePhase x = 1 ↔ x = 0 := by
  have : NeZero n := ⟨hn⟩
  rw [cyclePhase, ← orderOf_dvd_iff_pow_eq_one, sampled_order hn, ← ZMod.natCast_eq_zero_iff,
    ZMod.natCast_zmod_val]

theorem cycleDistance_neg (hn : n ≠ 0) (x : ZMod n) :
    cycleDistance (-x) = cycleDistance x := by
  rw [cycleDistance, cycleDistance, cyclePhase_neg hn, ← map_one (starRingEnd ℂ),
    ← map_sub, Complex.norm_conj, map_one]

theorem cycleDistance_pos_iff (hn : n ≠ 0) (x : ZMod n) :
    0 < cycleDistance x ↔ x ≠ 0 := by
  rw [cycleDistance, sq_pos_iff, norm_ne_zero_iff, sub_ne_zero, Ne, Ne, cyclePhase_eq_one hn]

theorem axis_unit_chord (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
  have h := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  linarith

theorem cycleDistance_re (x : ZMod n) :
    cycleDistance x = 2 - 2 * (cyclePhase x).re :=
  axis_unit_chord _ (cyclePhase_norm x)

theorem cycleDistance_cos (x : ZMod n) :
    cycleDistance x = 2 - 2 * cos (2 * (x.val * (π / n))) := by
  rw [cycleDistance_re, cyclePhase, phaseStep_pow_rot]
  simp only [rot, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

/-- R18. Wartość na pojedynczym kroku wynika z podwojenia kąta w działaniu Q. -/
theorem cycleDistance_one (hm : 2 ≤ m) : cycleDistance (1 : ZMod m) = cycleGap m := by
  have : Fact (1 < m) := ⟨hm⟩
  rw [cycleDistance_cos, ZMod.val_one, Nat.cast_one, one_mul, cos_two_mul_eq_one_sub, cycleGap]
  ring

theorem cycleGap_pos (hm : 2 ≤ m) : 0 < cycleGap m := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast show 1 < m from hm
  have h : 0 < sin (π / m) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos hm')
  exact mul_pos (by norm_num) (sq_pos_of_pos h)

theorem cycleGap_cos (m : ℕ) : cycleGap m = 2 - 2 * cos (2 * (π / m)) := by
  rw [cos_two_mul_eq_one_sub, cycleGap]
  ring

theorem cycle_half_angle_le (hm : m ≠ 0) {k : ℕ} (hk : 2 * k ≤ m) :
    2 * (k * (π / m)) ≤ π := by
  rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm π]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) pi_pos.le

/-- R19. Luki różnych długości są różne, także na granicy `m = 2`. -/
theorem cycleGap_strict (hm : 2 ≤ m) (hmn : m < n) : cycleGap n < cycleGap m := by
  have h : 2 * (π / m) ≤ π := by
    simpa only [Nat.cast_one, one_mul] using
      cycle_half_angle_le (m := m) (k := 1) (by omega) (by omega)
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * (π / n)) h
    (mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_left pi_pos (by positivity) (by exact_mod_cast hmn)) (by norm_num))
  rw [cycleGap_cos, cycleGap_cos]
  linarith

theorem cycleDistance_strict_half (hm : 2 ≤ m) (x : ZMod m)
    (hx : x ≠ 0) (h1 : x ≠ 1) (hh : 2 * x.val ≤ m) : cycleGap m < cycleDistance x := by
  have : NeZero m := ⟨by omega⟩
  have h0 := mt (ZMod.val_eq_zero x).mp hx
  have hne : x.val ≠ 1 := fun e => h1 (by rw [← ZMod.natCast_zmod_val x, e, Nat.cast_one])
  have hg : (1 : ℝ) < x.val := by exact_mod_cast show 1 < x.val by omega
  have hlt : 2 * (π / m) < 2 * (x.val * (π / m)) := by
    exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (by positivity) hg) (by norm_num)
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (cycle_half_angle_le (by omega) hh) hlt
  rw [cycleGap_cos, cycleDistance_cos]
  linarith

/-- R17. Na całym cyklu dokładnie klasy ±1 osiągają minimum poza zerem.
Druga połowa cyklu wraca do pierwszej przez zmianę znaku. -/
theorem cycle_minimum (hm : 2 ≤ m) (x : ZMod m) (hx : x ≠ 0) :
    cycleGap m ≤ cycleDistance x ∧ (cycleDistance x = cycleGap m ↔ x = 1 ∨ x = -1) := by
  have hn : m ≠ 0 := by omega
  have : NeZero m := ⟨hn⟩
  by_cases near : x = 1 ∨ x = -1
  · have eq : cycleDistance x = cycleGap m := by
      rcases near with rfl | rfl
      · exact cycleDistance_one hm
      · rw [cycleDistance_neg hn, cycleDistance_one hm]
    exact ⟨eq.ge, iff_of_true eq near⟩
  have hlt : cycleGap m < cycleDistance x := by
    by_cases h : 2 * x.val ≤ m
    · exact cycleDistance_strict_half hm x hx (fun e => near (.inl e)) h
    have : NeZero x := ⟨hx⟩
    rw [← cycleDistance_neg hn x]
    apply cycleDistance_strict_half hm _ (neg_ne_zero.mpr hx)
    · exact fun e => near (.inr (neg_eq_iff_eq_neg.mp e))
    · rw [ZMod.val_neg_of_ne_zero]
      omega
  exact ⟨hlt.le, iff_of_false hlt.ne' near⟩

/-! ### Interwał rzeczywistej orbity Q -/

/-- R73. Krok Q zachowuje N i X, więc cały jego interwał jest kwadratem cięciwy C. -/
theorem clock_chord_interval (w : ℝ) (u : SeedPair) :
    scalarInterval u (Q w u) = ‖blochC (Q w u) - blochC u‖ ^ 2 := by
  have h := chord_interval u (Q w u)
  rw [chordSq, Q_fixes_blochX, Q_preserves_normSq, norm_sub_rev (blochC u)] at h
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] using h.symm

/-- R17, R73. Dla dowolnego kąta Q interwał zależy od fazy i kwadratu
promienia wskazówki, bez normalizacji stanu i bez założenia okresu. -/
theorem Q_interval_phase (w : ℝ) (u : SeedPair) :
    scalarInterval u (Q w u) = 4 * sin w ^ 2 * ‖blochC u‖ ^ 2 := by
  have h : rot w ^ 2 = rot (2 * w) := by
    simpa only [phaseStep, pow_one, Nat.cast_one, one_mul] using phaseStep_pow_rot w 1
  have hu : ‖rot (2 * w)‖ = 1 := by rw [axisRot_exp, Complex.norm_exp_ofReal_mul_I]
  rw [clock_chord_interval, Q_advances_blochC, h, ← sub_one_mul, norm_mul, mul_pow,
    axis_unit_chord _ hu]
  simp only [rot, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, cos_two_mul_eq_one_sub]
  ring

/-- R73. W obu gałęziach iterowane wskazówki są identyczne. -/
theorem equal_dials (u : SeedPair) (w : ℝ) (k : ℕ) :
    blochC ((F w)^[k] u) = blochC ((Q w)^[k] u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      F_advances_blochC, Q_advances_blochC, ih]

/-- R17. Po każdym kroku Q odczyt C zyskuje dokładnie czynnik `phaseStep w`. -/
theorem axis_Q_dial (w : ℝ) (u : SeedPair) (k : ℕ) :
    blochC ((Q w)^[k] u) = phaseStep w ^ k * blochC u := by
  rw [← equal_dials, iterate_F_blochC]

theorem axis_Q_norm (w : ℝ) (u : SeedPair) (k : ℕ) :
    ‖blochC ((Q w)^[k] u)‖ = ‖blochC u‖ := by
  rw [axis_Q_dial, norm_mul, phaseStep_pow_rot, axisRot_exp,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- R17. Pomiar między dwiema chwilami orbity Q. Reprezentanta kroku wybieramy
w przedziale od zera do `n-1`, a początek `j` może leżeć w dowolnym obiegu. -/
def observed (u : SeedPair) (j : ℕ) (x : ZMod n) : ℝ :=
  scalarInterval ((Q (π / n))^[j] u) ((Q (π / n))^[j + x.val] u)

/-- R73. Dla F ten sam pomiar odtwarza cięciwa samej wskazówki.
Zmiana współrzędnej X w F pozostaje poza tym pomiarem. -/
theorem observed_dial_F (u : SeedPair) (j : ℕ) (x : ZMod n) :
    observed u j x =
      ‖blochC ((F (π / n))^[j + x.val] u) - blochC ((F (π / n))^[j] u)‖ ^ 2 := by
  rw [equal_dials, equal_dials, observed, Nat.add_comm j, Function.iterate_add_apply,
    iterate_Q (π / n) _ x.val, clock_chord_interval]

/-- R17. Kwadrat promienia jest jedynym czynnikiem zależnym od stanu.
Wzór obowiązuje dla każdej pary i każdej chwili początkowej. -/
theorem measured_any (u : SeedPair) (j : ℕ) (x : ZMod n) :
    observed u j x = cycleDistance x * ‖blochC u‖ ^ 2 := by
  rw [observed_dial_F, equal_dials, equal_dials, Nat.add_comm j, Function.iterate_add_apply,
    axis_Q_dial _ _ x.val, ← sub_one_mul, norm_mul, mul_pow, axis_Q_norm]
  rfl

/-- R17. Wybór reprezentanta klasy nie zmienia pomiaru interwału Q.
Obejmuje to także przesunięcia o dowolnie wiele pełnych obiegów. -/
theorem observed_natCast (hn : n ≠ 0) (u : SeedPair) (j k : ℕ) :
    observed u j (k : ZMod n) =
      scalarInterval ((Q (π / n))^[j] u) ((Q (π / n))^[j + k] u) := by
  have eq (w : ℝ) (v : SeedPair) :
      scalarInterval v ((Q w)^[k] v) = ‖blochC ((Q w)^[k] v) - blochC v‖ ^ 2 := by
    rw [iterate_Q, clock_chord_interval]
  rw [measured_any, cycleDistance, cyclePhase_natCast hn, Nat.add_comm j,
    Function.iterate_add_apply, eq, axis_Q_dial _ _ k, ← sub_one_mul, norm_mul, mul_pow, axis_Q_norm]

/-- R17. Zerowa wskazówka usuwa wszystkie rozróżnienia, również dla niezerowego kroku. -/
theorem observed_pos_iff (hn : n ≠ 0) (u : SeedPair) (j : ℕ) (x : ZMod n) :
    0 < observed u j x ↔ x ≠ 0 ∧ blochC u ≠ 0 := by
  rw [measured_any, mul_pos_iff, cycleDistance_pos_iff hn, sq_pos_iff, norm_ne_zero_iff]
  exact or_iff_left (fun h => (sq_nonneg _).not_gt h.2)

/-- R17. Dla zgaszonej tarczy wszystkie rzeczywiste interwały Q są zerowe. -/
theorem observed_dead (u : SeedPair) (dead : blochC u = 0) (j : ℕ) (x : ZMod n) :
    observed u j x = 0 := by
  rw [measured_any, dead, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]

/-! ### Jedna oś CRT z krokiem geometrycznym -/

/-- R17. Długość geometrycznego przesunięcia w jednostkach całego cyklu. -/
def axisStride (p : Factors n) : ℕ := n / side p

/-- R18. Luka odniesiona do długości wybranej osi CRT. -/
def axisGap (p : Factors n) : ℝ := cycleGap (side p)

theorem axisSide_dvd (p : Factors n) : side p ∣ n := Nat.ordProj_dvd n p.val

theorem axisSide_ge_two (p : Factors n) : 2 ≤ side p := by
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp p.property
  have he := hp.factorization_pos_of_dvd hn hd
  exact hp.two_le.trans (Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ he.ne'))

theorem axisSide_pos (p : Factors n) : 0 < side p :=
  lt_of_lt_of_le (by decide : 0 < 2) (axisSide_ge_two p)

theorem axisStride_mul_side (p : Factors n) : axisStride p * side p = n :=
  Nat.div_mul_cancel (axisSide_dvd p)

theorem axisStride_pos (hn : n ≠ 0) (p : Factors n) : 0 < axisStride p :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (axisSide_dvd p)) (axisSide_pos p)

theorem axisGap_pos (p : Factors n) : 0 < axisGap p := cycleGap_pos (axisSide_ge_two p)

theorem axisSide_coprime {p q : Factors n} (h : p ≠ q) :
    Nat.Coprime (side p) (side q) := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hq := Nat.prime_of_mem_primeFactors q.property
  exact ((Nat.coprime_primes hp hq).mpr (fun e => h (Subtype.ext e))).pow _ _

/-- R17. Krok osi p jest wielokrotnością długości każdej innej osi. -/
theorem other_side_dvd_stride {p q : Factors n} (h : q ≠ p) : side q ∣ axisStride p := by
  apply (axisSide_coprime h).dvd_of_dvd_mul_left
  rw [Nat.mul_comm, axisStride_mul_side]
  exact axisSide_dvd q

/-- R17. Parametr cykliczny pojedynczej osi w jednostkach geometrycznych. -/
def axisPoint (p : Factors n) (k : ZMod (side p)) : ZMod n :=
  (axisStride p : ZMod n) * (k.val : ZMod n)

theorem axisPoint_val (hn : n ≠ 0) (p : Factors n) (k : ZMod (side p)) :
    (axisPoint p k).val = axisStride p * k.val := by
  have : NeZero (side p) := ⟨(axisSide_pos p).ne'⟩
  rw [axisPoint, ← Nat.cast_mul, ZMod.val_natCast_of_lt]
  exact (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k) (axisStride_pos hn p)).trans_eq
    (axisStride_mul_side p)

theorem axisPoint_injective (hn : n ≠ 0) (p : Factors n) : Function.Injective (axisPoint p) := by
  have : NeZero (side p) := ⟨(axisSide_pos p).ne'⟩
  intro k l h
  have e := congrArg ZMod.val h
  rw [axisPoint_val hn, axisPoint_val hn] at e
  exact ZMod.val_injective _ (Nat.mul_left_cancel (axisStride_pos hn p) e)

theorem axisPoint_zero (p : Factors n) : axisPoint p 0 = 0 := by
  rw [axisPoint, ZMod.val_zero, Nat.cast_zero, mul_zero]

theorem axisPoint_one (p : Factors n) : axisPoint p 1 = (axisStride p : ZMod n) := by
  have : Fact (1 < side p) := ⟨axisSide_ge_two p⟩
  rw [axisPoint, ZMod.val_one, Nat.cast_one, mul_one]

theorem axisPoint_natCast (p : Factors n) (k : ℕ) :
    axisPoint p (k : ZMod (side p)) = (axisStride p : ZMod n) * (k : ZMod n) := by
  have : NeZero (side p) := ⟨(axisSide_pos p).ne'⟩
  rw [axisPoint, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val (k : ZMod (side p)))
  simpa only [axisStride_mul_side] using h.mul_left' (axisStride p)

theorem axisPoint_add (p : Factors n) (k l : ZMod (side p)) :
    axisPoint p (k + l) = axisPoint p k + axisPoint p l := by
  have : NeZero (side p) := ⟨(axisSide_pos p).ne'⟩
  obtain ⟨i, rfl⟩ := ZMod.natCast_zmod_surjective k
  obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective l
  rw [← Nat.cast_add, axisPoint_natCast, axisPoint_natCast, axisPoint_natCast, Nat.cast_add, mul_add]

theorem axisPoint_neg (p : Factors n) (k : ZMod (side p)) :
    axisPoint p (-k) = -axisPoint p k := by
  apply eq_neg_of_add_eq_zero_left
  rw [← axisPoint_add, neg_add_cancel, axisPoint_zero]

/-- R17, R18. Ograniczenie fazy całego zegara do osi jest jej pierwszą harmoniczną.
W szczególności nie wybieramy jako kroku samego idempotentu. -/
theorem cyclePhase_axisPoint (hn : n ≠ 0) (p : Factors n) (k : ZMod (side p)) :
    cyclePhase (axisPoint p k) = cyclePhase k := by
  rw [cyclePhase, cyclePhase, axisPoint_val hn, phaseStep_pow_rot, phaseStep_pow_rot,
    Nat.cast_mul, axisStride, Nat.cast_div (axisSide_dvd p)
      (by exact_mod_cast (axisSide_pos p).ne')]
  have hm := axisSide_pos p
  congr 1
  field_simp

theorem cycleDistance_axisPoint (hn : n ≠ 0) (p : Factors n) (k : ZMod (side p)) :
    cycleDistance (axisPoint p k) = cycleDistance k := by
  rw [cycleDistance, cycleDistance, cyclePhase_axisPoint hn]

/-- R17. Pozostałe składowe CRT przesunięcia znikają. -/
def AxisFrozen (hn : n ≠ 0) (p : Factors n) (x : ZMod n) : Prop :=
  ∀ q, q ≠ p → splitClock hn x q = 0

/-- R17. Warunek na różnicę dokładnie opisuje niezmienność pozostałych odczytów
w dowolnej chwili bazowej. -/
theorem frozen_at (hn : n ≠ 0) (p : Factors n) (j x : ZMod n) :
    (∀ q, q ≠ p → splitClock hn (j + x) q = splitClock hn j q) ↔ AxisFrozen hn p x := by
  simp only [AxisFrozen, map_add, Pi.add_apply, add_eq_left]

theorem axis_beam_coord (hn : n ≠ 0) (p q : Factors n) :
    splitClock hn (beam hn p) q = if q = p then 1 else 0 := by
  rw [beam, RingEquiv.apply_symm_apply]

theorem frozen_iff_beam (hn : n ≠ 0) (p : Factors n) (x : ZMod n) :
    AxisFrozen hn p x ↔ beam hn p * x = x := by
  rw [← (splitClock hn).injective.eq_iff, map_mul]
  constructor
  · intro h
    funext q
    rw [Pi.mul_apply, axis_beam_coord]
    by_cases hq : q = p
    · rw [ite_eq_left hq, one_mul]
    · rw [ite_eq_right hq, zero_mul, h q hq]
  · intro h q hq
    have e := congrFun h q
    rw [Pi.mul_apply, axis_beam_coord, ite_eq_right hq, zero_mul] at e
    exact e.symm

/-- R17. Zamrożenie wszystkich etykiet oprócz p jest równoważne podzielności
przesunięcia przez `n / side p`. -/
theorem frozen_iff_dvd (hn : n ≠ 0) (p : Factors n) (x : ZMod n) :
    AxisFrozen hn p x ↔ axisStride p ∣ x.val := by
  have : NeZero n := ⟨hn⟩
  constructor
  · intro h
    have e : (side p : ZMod n) * x = 0 := by
      apply (splitClock hn).injective
      funext q
      rw [map_mul, map_natCast, map_zero, Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply]
      by_cases hq : q = p
      · subst q
        rw [ZMod.natCast_self, zero_mul]
      · rw [h q hq, mul_zero]
    apply Nat.dvd_of_mul_dvd_mul_left (axisSide_pos p)
    rw [Nat.mul_comm (side p) (axisStride p), axisStride_mul_side, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_mul, ZMod.natCast_zmod_val, e]
  · intro h q hq
    rw [← ZMod.natCast_zmod_val x, map_natCast, Pi.natCast_apply, ZMod.natCast_eq_zero_iff]
    exact (other_side_dvd_stride hq).trans h

/-- R17. Całe włókno dopuszczalnych przesunięć jest jednym cyklem długości
`side p` z parametrem geometrycznym, bez warunku metrycznego w definicji. -/
theorem frozen_iff_axisPoint (hn : n ≠ 0) (p : Factors n) (x : ZMod n) :
    AxisFrozen hn p x ↔ ∃ k : ZMod (side p), axisPoint p k = x := by
  have : NeZero n := ⟨hn⟩
  rw [frozen_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ZMod (side p)), ?_⟩
    rw [axisPoint_natCast, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  · rintro ⟨k, rfl⟩
    rw [axisPoint_val hn]
    exact Nat.dvd_mul_right _ _

theorem frozen_stride (hn : n ≠ 0) (p : Factors n) :
    AxisFrozen hn p (axisStride p : ZMod n) :=
  (frozen_iff_axisPoint hn p _).mpr ⟨1, axisPoint_one p⟩

theorem other_beam_kills (hn : n ≠ 0) {p q : Factors n} (hq : q ≠ p)
    {x : ZMod n} (h : AxisFrozen hn p x) : beam hn q * x = 0 := by
  apply (splitClock hn).injective
  funext r
  rw [map_mul, map_zero, Pi.mul_apply, axis_beam_coord, Pi.zero_apply]
  by_cases hr : r = q
  · subst r
    rw [h q hq, mul_zero]
  · rw [ite_eq_right hr, zero_mul]

/-- R17. Dla dowolnego autonomicznego rozkładu z R14, gdy pierwszą etykietę
reprezentuje selektor p, zamrożenie drugiej daje dokładnie to samo włókno CRT.
Nie zakładamy struktury algebraicznej na nazwach etykiet. -/
theorem split_frozen_iff {A B : Type} {a : ZMod n → A} {b : ZMod n → B}
    (hn : n ≠ 0) (s : Split a b) (p : Factors n) (ha : Represents a (beam hn p))
    (j x : ZMod n) : b (j + x) = b j ↔ AxisFrozen hn p x := by
  have rev : Split b a := by
    refine ⟨s.right, s.left, ?_, fun x y h g => s.exact' x y g h⟩
    intro x y
    obtain ⟨t, h, g⟩ := s.free y x
    exact ⟨t, g, h⟩
  obtain ⟨f, hf, _⟩ := split_idempotent hn rev
  obtain ⟨t, h1, h0⟩ := s.free 1 0
  have ht : beam hn p * t = beam hn p := by simpa only [ha.2, mul_one] using h1
  have ft : f * t = 0 := by simpa only [hf.2, mul_zero] using h0
  have orth : f * beam hn p = 0 := by
    calc
      _ = f * (beam hn p * t) := by rw [ht]
      _ = beam hn p * (f * t) := by ring
      _ = 0 := by rw [ft, mul_zero]
  rw [hf.2, mul_add, add_eq_left, frozen_iff_beam]
  constructor
  · intro h
    apply s.exact'
    · rw [ha.2, ← mul_assoc, ha.1]
    · rw [hf.2, ← mul_assoc, orth, zero_mul, h]
  · intro h
    calc
      _ = f * (beam hn p * x) := by rw [h]
      _ = 0 := by rw [← mul_assoc, orth, zero_mul]

/-- R17. W pełnej rodzinie z R14 warunek obejmuje wszystkie pozostałe
etykiety, także przy różnych typach ich wartości. -/
theorem complete_frozen_iff {ι : Type} {Y : ι → Type} {a : ∀ i, ZMod n → Y i}
    (hn : n ≠ 0) (c : Complete a) (i : ι) (j x : ZMod n) :
    (∀ t, t ≠ i → a t (j + x) = a t j) ↔ AxisFrozen hn (labelingEquiv hn c i) x := by
  rw [frozen_iff_beam]
  obtain ⟨hi, ho⟩ := isolated_step hn c i j x
  constructor
  · intro h
    apply add_left_cancel (a := j)
    apply c.exact'
    intro t
    by_cases ht : t = i
    · subst t
      exact hi
    · exact (ho t ht).trans (h t ht).symm
  · intro h
    rw [h] at ho
    exact ho

/-! ### Minimum interwału i rozróżnienie zwrotów -/

/-- R18. Kwadrat jednostkowej cięciwy geometrycznego kroku jest luką osi. -/
theorem gap_distance (hn : n ≠ 0) (p : Factors n) :
    cycleDistance (axisStride p : ZMod n) = axisGap p := by
  rw [← axisPoint_one, cycleDistance_axisPoint hn, cycleDistance_one (axisSide_ge_two p), axisGap]

/-- R18. Pomiar skoku `n / m` to `4 sin²(π/m) ‖C‖²` w każdej chwili.
Identyfikację luki z najmniejszą dodatnią wartością własną daje `axis_first_gap`. -/
theorem metric_spectrum (hn : n ≠ 0) (u : SeedPair) (j : ℕ) (p : Factors n) :
    observed u j (axisStride p : ZMod n) = axisGap p * ‖blochC u‖ ^ 2 := by
  rw [measured_any, gap_distance hn]

theorem axisStride_ne_zero (hn : n ≠ 0) (p : Factors n) : (axisStride p : ZMod n) ≠ 0 :=
  (cycleDistance_pos_iff hn _).mp ((gap_distance hn p).symm ▸ axisGap_pos p)

/-- R17. Po zamrożeniu pozostałych etykiet minimum kwadratu cięciwy na
jednostkowym okręgu osiągają dokładnie kroki ±n/m. -/
theorem axis_distance_minimum (hn : n ≠ 0) (p : Factors n) (x : ZMod n)
    (hf : AxisFrozen hn p x) (hx : x ≠ 0) :
    axisGap p ≤ cycleDistance x ∧
      (cycleDistance x = axisGap p ↔ x = (axisStride p : ZMod n) ∨ x = -(axisStride p : ZMod n)) := by
  obtain ⟨k, rfl⟩ := (frozen_iff_axisPoint hn p x).mp hf
  have hk : k ≠ 0 := by
    rintro rfl
    exact hx (axisPoint_zero p)
  rw [cycleDistance_axisPoint hn, ← axisPoint_one, ← axisPoint_neg,
    (axisPoint_injective hn p).eq_iff, (axisPoint_injective hn p).eq_iff]
  exact cycle_minimum (axisSide_ge_two p) k hk

/-- R17. Minimum liczymy wśród dopuszczalnych przesunięć o dodatnim interwale. -/
def IsAxisNear (allowed : ZMod n → Prop) (u : SeedPair) (j : ℕ) (x : ZMod n) : Prop :=
  allowed x ∧ 0 < observed u j x ∧
    ∀ y, allowed y → 0 < observed u j y → observed u j x ≤ observed u j y

/-- R17. Najbliższe dopuszczalne przesunięcia każdej żywej orbity Q w jednej
osi CRT to ±n/m. Wyznaczamy odległość, bez postulatu sprzężenia. -/
theorem nearest (hn : n ≠ 0) (p : Factors n) (u : SeedPair) (live : blochC u ≠ 0)
    (j : ℕ) (x : ZMod n) :
    IsAxisNear (AxisFrozen hn p) u j x ↔
      x = (axisStride p : ZMod n) ∨ x = -(axisStride p : ZMod n) := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr live)
  have hs := axisStride_ne_zero hn p
  have hf := frozen_stride hn p
  constructor
  · rintro ⟨h, hx, hmin⟩
    have low := axis_distance_minimum hn p x h ((observed_pos_iff hn u j x).mp hx).1
    have high := hmin _ hf ((observed_pos_iff hn u j _).mpr ⟨hs, live⟩)
    rw [measured_any, metric_spectrum hn] at high
    exact low.2.mp (le_antisymm ((mul_le_mul_iff_left₀ hp).mp high) low.1)
  · intro step
    have good : AxisFrozen hn p x ∧ x ≠ 0 := by
      rcases step with rfl | rfl
      · exact ⟨hf, hs⟩
      · refine ⟨?_, neg_ne_zero.mpr hs⟩
        rw [frozen_iff_beam, mul_neg, (frozen_iff_beam hn p _).mp hf]
    refine ⟨good.1, (observed_pos_iff hn u j x).mpr ⟨good.2, live⟩, ?_⟩
    intro y fy hy
    rw [measured_any, measured_any, (axis_distance_minimum hn p x good.1 good.2).2.mpr step]
    exact mul_le_mul_of_nonneg_right
      (axis_distance_minimum hn p y fy ((observed_pos_iff hn u j y).mp hy).1).1 hp.le

/-- R17. Dowolny autonomiczny odczyt dopełniający można zamrozić w chwili j.
Minimalizacja rzeczywistych interwałów Q daje ten sam zbiór ±n/m dla każdej
niezerowej wskazówki, niezależnie od nazw obu etykiet. -/
theorem nearest_any {A B : Type} {a : ZMod n → A} {b : ZMod n → B}
    (hn : n ≠ 0) (s : Split a b) (p : Factors n) (ha : Represents a (beam hn p))
    (u : SeedPair) (live : blochC u ≠ 0) (j : ℕ) (x : ZMod n) :
    IsAxisNear (fun y => b ((j : ZMod n) + y) = b j) u j x ↔
      x = (axisStride p : ZMod n) ∨ x = -(axisStride p : ZMod n) := by
  have h : (fun y => b ((j : ZMod n) + y) = b j) = AxisFrozen hn p :=
    funext fun y => propext (split_frozen_iff hn s p ha j y)
  rw [h, nearest hn p u live]

/-- R17. W pełnym rozkładzie etykiet z R14 wynik obowiązuje dla każdej z nich
po ustaleniu wszystkich pozostałych. -/
theorem nearest_complete {ι : Type} {Y : ι → Type} {a : ∀ i, ZMod n → Y i}
    (hn : n ≠ 0) (c : Complete a) (i : ι) (u : SeedPair) (live : blochC u ≠ 0)
    (j : ℕ) (x : ZMod n) :
    let p := labelingEquiv hn c i
    IsAxisNear (fun y => ∀ t, t ≠ i → a t ((j : ZMod n) + y) = a t j) u j x ↔
      x = (axisStride p : ZMod n) ∨ x = -(axisStride p : ZMod n) := by
  dsimp only
  have h : (fun y => ∀ t, t ≠ i → a t ((j : ZMod n) + y) = a t j) =
      AxisFrozen hn (labelingEquiv hn c i) :=
    funext fun y => propext (complete_frozen_iff hn c i j y)
  rw [h, nearest hn _ u live]

/-- R17. Oba znaki oznaczają tę samą klasę dokładnie na osi dwupunktowej. -/
theorem axis_signs_coincide (hn : n ≠ 0) (p : Factors n) :
    -(axisStride p : ZMod n) = (axisStride p : ZMod n) ↔ side p = 2 := by
  rw [← axisPoint_one, ← axisPoint_neg, (axisPoint_injective hn p).eq_iff, ZMod.neg_one_eq_one_iff]
  have h := axisSide_ge_two p
  omega

theorem axisStride_phase (hn : n ≠ 0) (p : Factors n) :
    cyclePhase (axisStride p : ZMod n) = rot (2 * (π / side p)) := by
  have : Fact (1 < side p) := ⟨axisSide_ge_two p⟩
  rw [← axisPoint_one, cyclePhase_axisPoint hn, cyclePhase, phaseStep_pow_rot,
    ZMod.val_one, Nat.cast_one, one_mul]

/-- R17. Dopiero dla m większego od dwóch dodatnia część urojona mnożnika
fazy rozróżnia przedni krok od tylnego wśród najbliższych przesunięć. -/
theorem directed (hn : n ≠ 0) (p : Factors n) (hm : 2 < side p)
    (u : SeedPair) (live : blochC u ≠ 0) (j : ℕ) (x : ZMod n) :
    IsAxisNear (AxisFrozen hn p) u j x ∧ 0 < (cyclePhase x).im ↔
      x = (axisStride p : ZMod n) := by
  have pos : 0 < (cyclePhase (axisStride p : ZMod n)).im := by
    rw [axisStride_phase hn]
    simp only [rot, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (side p : ℝ)), mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) pi_pos
  rw [nearest hn p u live]
  constructor
  · rintro ⟨e | e, h⟩
    · exact e
    · rw [e, cyclePhase_neg hn, Complex.conj_im] at h
      linarith
  · rintro rfl
    exact ⟨Or.inl rfl, pos⟩

/-! ### Widmo drugiej różnicy

Normalizacja to `2f(j) - f(j+s) - f(j-s)`, również wtedy, gdy oba przesunięcia
są równe. Nie dzielimy przez dwa ani przez długość kroku do kwadratu.
-/

/-- R18. Druga różnica z dodatnim znakiem na przekątnej. -/
def cycleSecondDiff (s : ZMod n) : Module.End ℂ (ZMod n → ℂ) where
  toFun f j := 2 * f j - f (j + s) - f (j - s)
  map_add' f g := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' z f := by
    funext j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem cycleSecondDiff_apply (s : ZMod n) (f : ZMod n → ℂ) (j : ZMod n) :
    cycleSecondDiff s f j = 2 * f j - f (j + s) - f (j - s) := rfl

/-- R18. Funkcja harmoniczna o częstości k na całym cyklu. -/
def cycleMode (k j : ZMod n) : ℂ := cyclePhase (k * j)

/-- R18. Druga różnica wzdłuż pojedynczej osi w jednostkach geometrycznych. -/
def axisOp (p : Factors n) : Module.End ℂ (ZMod n → ℂ) :=
  cycleSecondDiff (axisStride p : ZMod n)

/-- R18. Pierwszą harmoniczną osi otrzymujemy, ograniczając fazę do selektora
CRT. Na geometrycznym kroku tej osi faza przyrasta o 2π/m. -/
def channel (hn : n ≠ 0) (p : Factors n) : ZMod n → ℂ := cycleMode (beam hn p)

theorem cycleMode_zero (k : ZMod n) : cycleMode k 0 = 1 := by
  rw [cycleMode, mul_zero, cyclePhase_zero]

theorem cycleMode_ne_zero (k : ZMod n) : cycleMode k ≠ 0 := by
  intro h
  have e := cycleMode_zero k
  rw [h, Pi.zero_apply] at e
  exact zero_ne_one e

theorem cycleDistance_complex (hn : n ≠ 0) (x : ZMod n) :
    (cycleDistance x : ℂ) = 2 - cyclePhase x - cyclePhase (-x) := by
  rw [cycleDistance_re, Complex.ofReal_sub, Complex.ofReal_ofNat, ← Complex.add_conj,
    cyclePhase_neg hn]
  ring

/-- R18. Wartość własna trybu k przy kroku s pochodzi z cięciwy fazy k·s. -/
theorem cycleMode_response (hn : n ≠ 0) (s k j : ZMod n) :
    cycleSecondDiff s (cycleMode k) j = (cycleDistance (k * s) : ℂ) * cycleMode k j := by
  rw [cycleSecondDiff_apply, cycleDistance_complex hn]
  simp only [cycleMode, sub_eq_add_neg, mul_add, mul_neg, cyclePhase_add hn]
  ring

theorem cycleMode_eigenvector (hn : n ≠ 0) (s k : ZMod n) :
    (cycleSecondDiff s).HasEigenvector (cycleDistance (k * s) : ℂ) (cycleMode k) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨funext (cycleMode_response hn s k), cycleMode_ne_zero k⟩

/-- R18. Suma faz po wszystkich częstotliwościach zeruje się poza początkiem cyklu. -/
theorem cycle_orthogonality [NeZero n] (x : ZMod n) :
    (∑ k : ZMod n, cyclePhase (k * x)) = if x = 0 then (n : ℂ) else 0 := by
  have hn := NeZero.ne n
  by_cases h : x = 0
  · subst x
    simp [cyclePhase_zero, ZMod.card]
  rw [ite_eq_right h]
  have e : (∑ k : ZMod n, cyclePhase (k * x)) =
      (∑ k : ZMod n, cyclePhase (k * x)) * cyclePhase x := by
    calc
      _ = ∑ k : ZMod n, cyclePhase ((k + 1) * x) :=
        (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun k => cyclePhase (k * x))).symm
      _ = _ := by
        simp only [add_mul, one_mul, cyclePhase_add hn, Finset.sum_mul]
  have nz : cyclePhase x - 1 ≠ 0 := sub_ne_zero.mpr (mt (cyclePhase_eq_one hn x).mp h)
  apply (mul_eq_zero.mp _).resolve_right nz
  rw [mul_sub, mul_one, ← e, sub_self]

/-- R18. Jawny wzór odtwarzania funkcji z sum harmonicznych.
Służy do wykluczenia dodatkowych wartości własnych. -/
theorem cycle_reconstruction [NeZero n] (f : ZMod n → ℂ) (t : ZMod n) :
    (n : ℂ) * f t =
      ∑ k : ZMod n, (∑ j : ZMod n, cycleMode k j * f j) * cycleMode k (-t) := by
  calc
    _ = ∑ j : ZMod n, (∑ k : ZMod n, cyclePhase (k * (j - t))) * f j := by
      simp only [cycle_orthogonality, sub_eq_zero]
      simp
    _ = _ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      rw [sub_eq_add_neg, mul_add, cyclePhase_add (NeZero.ne n), cycleMode, cycleMode]
      ring

theorem cycleMode_separates [NeZero n] (f : ZMod n → ℂ) (hf : f ≠ 0) :
    ∃ k : ZMod n, (∑ j : ZMod n, cycleMode k j * f j) ≠ 0 := by
  by_contra! h
  apply hf
  funext t
  have e := cycle_reconstruction f t
  simp only [h, zero_mul, Finset.sum_const_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast NeZero.ne n)

theorem cycle_sum_shift [NeZero n] (s : ZMod n) (f g : ZMod n → ℂ) :
    (∑ j : ZMod n, f j * g (j + s)) = ∑ j : ZMod n, f (j - s) * g j := by
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun j => f (j - s) * g j)]
  apply Finset.sum_congr rfl
  intro j _
  change f j * g (j + s) = f (j + s - s) * g (j + s)
  rw [add_sub_cancel_right]

theorem cycle_diff_swap [NeZero n] (s : ZMod n) (f g : ZMod n → ℂ) :
    (∑ j : ZMod n, f j * cycleSecondDiff s g j) =
      ∑ j : ZMod n, cycleSecondDiff s f j * g j := by
  have h : (∑ j : ZMod n, f j * g (j - s)) = ∑ j : ZMod n, f (j + s) * g j := by
    simpa only [sub_eq_add_neg, neg_neg] using cycle_sum_shift (-s) f g
  simp only [cycleSecondDiff_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [cycle_sum_shift s, h, sub_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- R18. Pełne widmo drugiej różnicy na cyklu. Dopuszczamy dowolny krok s,
w tym taki, który rozcina cykl na wiele rozłącznych orbit. -/
theorem cycle_spectrum_iff (hn : n ≠ 0) (s : ZMod n) (z : ℂ) :
    (cycleSecondDiff s).HasEigenvalue z ↔
      ∃ k : ZMod n, z = (cycleDistance (k * s) : ℂ) := by
  have : NeZero n := ⟨hn⟩
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h.exists_hasEigenvector
    obtain ⟨k, hk⟩ := cycleMode_separates f (Module.End.hasEigenvector_iff.mp hf).2
    refine ⟨k, mul_right_cancel₀ hk ?_⟩
    calc
      _ = ∑ j : ZMod n, cycleMode k j * cycleSecondDiff s f j := by
        rw [hf.apply_eq_smul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      _ = ∑ j : ZMod n, cycleSecondDiff s (cycleMode k) j * f j :=
        cycle_diff_swap s _ _
      _ = _ := by simp only [cycleMode_response hn, Finset.mul_sum, mul_assoc]
  · rintro ⟨k, rfl⟩
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨cycleMode k, Module.End.hasEigenvector_iff.mp (cycleMode_eigenvector hn s k)⟩

/-- R18. Na pojedynczym cyklu długości m najmniejszą dodatnią wartością
własną jest dokładnie `4 sin²(π/m)`. -/
theorem cycle_first_gap (hm : 2 ≤ m) :
    IsLeast {r : ℝ | 0 < r ∧ (cycleSecondDiff (1 : ZMod m)).HasEigenvalue (r : ℂ)}
      (cycleGap m) := by
  have hn : m ≠ 0 := by omega
  refine ⟨⟨cycleGap_pos hm, (cycle_spectrum_iff hn _ _).mpr ⟨1, ?_⟩⟩, ?_⟩
  · rw [one_mul, cycleDistance_one hm]
  · rintro r ⟨hr, he⟩
    obtain ⟨k, hk⟩ := (cycle_spectrum_iff hn _ _).mp he
    rw [mul_one, Complex.ofReal_inj] at hk
    rw [hk] at hr ⊢
    exact (cycle_minimum hm k ((cycleDistance_pos_iff hn k).mp hr)).1

/-- R18. Ten sam wynik na całym zegarze dla operatora z krokiem `n/m`.
Wielokrotność zera poza wybraną osią nie zmniejsza luki dodatniej. -/
theorem axis_first_gap (hn : n ≠ 0) (p : Factors n) :
    IsLeast {r : ℝ | 0 < r ∧ (axisOp p).HasEigenvalue (r : ℂ)} (axisGap p) := by
  unfold axisOp
  refine ⟨⟨axisGap_pos p, (cycle_spectrum_iff hn _ _).mpr ⟨1, ?_⟩⟩, ?_⟩
  · rw [one_mul, gap_distance hn]
  · rintro r ⟨hr, he⟩
    obtain ⟨k, hk⟩ := (cycle_spectrum_iff hn _ _).mp he
    rw [Complex.ofReal_inj] at hk
    rw [hk] at hr ⊢
    have frozen : AxisFrozen hn p (k * (axisStride p : ZMod n)) := by
      rw [frozen_iff_beam, mul_left_comm, (frozen_iff_beam hn p _).mp (frozen_stride hn p)]
    exact (axis_distance_minimum hn p _ frozen ((cycleDistance_pos_iff hn _).mp hr)).1

/-- R18. Znormalizowany pomiar najbliższego kroku na żywej orbicie jest
najmniejszą dodatnią wartością własną wybranej drugiej różnicy.
Nie utożsamiamy tej liczby z masą ani nie postulujemy dynamiki. -/
theorem metric_first_eigenvalue (hn : n ≠ 0) (u : SeedPair) (live : blochC u ≠ 0)
    (j : ℕ) (p : Factors n) (x : ZMod n) (near : IsAxisNear (AxisFrozen hn p) u j x) :
    IsLeast {r : ℝ | 0 < r ∧ (axisOp p).HasEigenvalue (r : ℂ)}
      (observed u j x / ‖blochC u‖ ^ 2) := by
  have eq : cycleDistance x = axisGap p := by
    rcases (nearest hn p u live j x).mp near with rfl | rfl
    · exact gap_distance hn p
    · rw [cycleDistance_neg hn, gap_distance hn]
  rw [measured_any, eq, mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr live))]
  exact axis_first_gap hn p

/-- R18. Współrzędna harmoniczna na wybranej osi jest dokładnie pierwszym
tonem w wyprowadzonej powyżej numeracji geometrycznej. -/
theorem channel_axisPoint (hn : n ≠ 0) (p : Factors n) (k : ZMod (side p)) :
    channel hn p (axisPoint p k) = cyclePhase k := by
  have hf := (frozen_iff_axisPoint hn p _).mpr ⟨k, rfl⟩
  rw [channel, cycleMode, (frozen_iff_beam hn p _).mp hf, cyclePhase_axisPoint hn]

theorem channel_zero (hn : n ≠ 0) (p : Factors n) : channel hn p 0 = 1 :=
  cycleMode_zero _

/-- R18. Na swoim pierwszym tonie operator osi odpowiada luką, a każdy
pierwszy ton pozostałych osi zeruje. -/
theorem axis_channel (hn : n ≠ 0) (p q : Factors n) (j : ZMod n) :
    axisOp p (channel hn q) j = if p = q then (axisGap p : ℂ) * channel hn q j else 0 := by
  rw [axisOp, channel, cycleMode_response hn]
  by_cases h : p = q
  · subst q
    rw [ite_eq_left rfl, (frozen_iff_beam hn p _).mp (frozen_stride hn p), gap_distance hn]
  · rw [ite_eq_right h, other_beam_kills hn (Ne.symm h) (frozen_stride hn p)]
    simp [cycleDistance, cyclePhase_zero]

/-- R18. Kanał jest niezerowym wektorem własnym, a na k kolejnych skokach
geometrycznych mnoży się przez k-tą potęgę pierwszego tonu osi.
Rząd tego mnożnika przy pojedynczym kroku wynosi dokładnie m. -/
theorem axis_first_harmonic (hn : n ≠ 0) (p : Factors n) :
    (axisOp p).HasEigenvector (axisGap p : ℂ) (channel hn p) ∧
    orderOf (phaseStep (π / side p)) = side p ∧
    ∀ (j : ZMod n) (k : ℕ), channel hn p (j + (axisStride p : ZMod n) * (k : ZMod n)) =
      phaseStep (π / side p) ^ k * channel hn p j := by
  refine ⟨?_, sampled_order (axisSide_pos p).ne', ?_⟩
  · rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, cycleMode_ne_zero _⟩
    funext j
    rw [axis_channel, ite_eq_left rfl, Pi.smul_apply, smul_eq_mul]
  · intro j k
    rw [← axisPoint_natCast]
    calc
      _ = channel hn p (axisPoint p (k : ZMod (side p))) * channel hn p j := by
        simp only [channel, cycleMode, mul_add, cyclePhase_add hn, mul_comm]
      _ = _ := by rw [channel_axisPoint hn, cyclePhase_natCast (axisSide_pos p).ne']

/-- R18. Wzdłuż własnej osi kanał powraca do odczytu początkowego dokładnie
po wielokrotnościach m kroków geometrycznych, przy każdym wyborze początku. -/
theorem channel_return_iff (hn : n ≠ 0) (p : Factors n) (j : ZMod n) (k : ℕ) :
    channel hn p (j + (axisStride p : ZMod n) * (k : ZMod n)) = channel hn p j ↔
      side p ∣ k := by
  obtain ⟨_, ho, hs⟩ := axis_first_harmonic hn p
  have nz : channel hn p j ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [channel, cycleMode, cyclePhase_norm]
    exact one_ne_zero
  have h : side p ∣ k ↔ phaseStep (π / side p) ^ k = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ho]
  rw [h, hs]
  exact ⟨fun e => mul_right_cancel₀ nz (e.trans (one_mul _).symm), fun e => by rw [e, one_mul]⟩

/-! ### Kalibracja odpowiedzi pierwszych harmonicznych -/

/-- R19. Suma drugich różnic z zadanymi wagami rzeczywistymi.
Jest to wybrany operator liniowy na funkcjach zespolonych na cyklu. -/
def clockL (a : Factors n → ℝ) : Module.End ℂ (ZMod n → ℂ) :=
  ∑ p : Factors n, (a p : ℂ) • axisOp p

/-- R19. Każdy kanał widzi wyłącznie swój składnik sumy ważonej. -/
theorem clockL_channel (hn : n ≠ 0) (a : Factors n → ℝ) (p : Factors n) (j : ZMod n) :
    clockL a (channel hn p) j = ((a p * axisGap p : ℝ) : ℂ) * channel hn p j := by
  simp only [clockL, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, axis_channel hn, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Complex.ofReal_mul, mul_assoc]

/-- R19. Zadana wspólna odpowiedź c na pierwszych harmonicznych jest równoważna
kalibracji odwrotnie proporcjonalnej do dodatnich luk. Równanie nie wybiera c. -/
theorem calibrated_channels (hn : n ≠ 0) (a : Factors n → ℝ) (c : ℝ) :
    (∀ p j, clockL a (channel hn p) j = (c : ℂ) * channel hn p j) ↔
      ∀ p, a p = c / axisGap p := by
  constructor
  · intro tune p
    have e := tune p 0
    rw [clockL_channel hn, channel_zero, mul_one, mul_one, Complex.ofReal_inj] at e
    exact (eq_div_iff (axisGap_pos p).ne').mpr e
  · intro h p j
    rw [clockL_channel hn, (eq_div_iff (axisGap_pos p).ne').mp (h p)]

/-- R19. Każda wybrana dodatnia skala c dopuszcza dokładnie jeden układ wag,
a wszystkie jego współczynniki są dodatnie. -/
theorem unique_positive_weights (hn : n ≠ 0) (c : ℝ) (hc : 0 < c) :
    ∃! a : Factors n → ℝ, (∀ p, 0 < a p) ∧
      ∀ p j, clockL a (channel hn p) j = (c : ℂ) * channel hn p j := by
  refine ⟨fun p => c / axisGap p, ⟨fun p => div_pos hc (axisGap_pos p), ?_⟩, ?_⟩
  · exact (calibrated_channels hn _ c).mpr (fun _ => rfl)
  · intro a ha
    exact funext ((calibrated_channels hn a c).mp ha.2)

theorem axisGap_injective : Function.Injective (@axisGap n) := by
  intro p q eq
  have he : side p = side q := by
    rcases lt_trichotomy (side p) (side q) with h | h | h
    · exact False.elim ((cycleGap_strict (axisSide_ge_two p) h).ne eq.symm)
    · exact h
    · exact False.elim ((cycleGap_strict (axisSide_ge_two q) h).ne eq)
  by_contra h
  have one := (axisSide_coprime h).eq_one_of_dvd (dvd_of_eq he)
  have := axisSide_ge_two p
  omega

/-- R19. Różne osie CRT nie mają równych wag przy tej samej niezerowej odpowiedzi.
Warunek kalibracji jest dodatkowym wyborem, bez wprowadzania wag do dynamiki. -/
theorem no_equal_weights (hn : n ≠ 0) (p q : Factors n) (different : p ≠ q)
    (a : Factors n → ℝ) (c : ℝ) (hc : c ≠ 0)
    (tuned : ∀ t j, clockL a (channel hn t) j = (c : ℂ) * channel hn t j) : a p ≠ a q := by
  have h := (calibrated_channels hn a c).mp tuned
  have hp := (eq_div_iff (axisGap_pos p).ne').mp (h p)
  have hq := (eq_div_iff (axisGap_pos q).ne').mp (h q)
  have nz : a p ≠ 0 := by rw [h p]; exact div_ne_zero hc (axisGap_pos p).ne'
  intro e
  rw [← e] at hq
  exact different (axisGap_injective (mul_left_cancel₀ nz (hp.trans hq.symm)))

/-- R19. Na żywej orbicie Q kalibrację można równoważnie wyrazić iloczynem
wagi i mierzonego interwału. Wspólny czynnik `‖C‖²` wolno skrócić dzięki
założeniu niezerowej wskazówki. -/
theorem measured_weights (hn : n ≠ 0) (u : SeedPair) (live : blochC u ≠ 0)
    (j : ℕ) (a : Factors n → ℝ) (c : ℝ) :
    (∀ p i, clockL a (channel hn p) i = (c : ℂ) * channel hn p i) ↔
      ∀ p, a p * observed u j (axisStride p : ZMod n) = c * ‖blochC u‖ ^ 2 := by
  rw [calibrated_channels hn]
  apply forall_congr'
  intro p
  rw [eq_div_iff (axisGap_pos p).ne', metric_spectrum hn, ← mul_assoc,
    mul_left_inj' (pow_ne_zero _ (norm_ne_zero_iff.mpr live))]

/-- R19. Jawna postać wag w jednostkach zmierzonego interwału na żywej orbicie. -/
theorem weights_from_intervals (hn : n ≠ 0) (u : SeedPair) (live : blochC u ≠ 0)
    (j : ℕ) (a : Factors n → ℝ) (c : ℝ) :
    (∀ p i, clockL a (channel hn p) i = (c : ℂ) * channel hn p i) ↔
      ∀ p, a p = c * ‖blochC u‖ ^ 2 / observed u j (axisStride p : ZMod n) := by
  rw [measured_weights hn u live j]
  apply forall_congr'
  intro p
  have h := (observed_pos_iff hn u j _).mpr ⟨axisStride_ne_zero hn p, live⟩
  exact (eq_div_iff h.ne').symm

/-! ### Cztery fazy i wybór projekcji -/

/-- R73. Na cyklu długości 4 obie ćwiartki mają kwadrat cięciwy 2,
a pół obrotu daje kwadrat cięciwy 4. -/
theorem cycle_four_chords :
    cycleDistance (1 : ZMod 4) = 2 ∧ cycleDistance (-1 : ZMod 4) = 2 ∧
      cycleDistance (2 : ZMod 4) = 4 := by
  have h : cycleDistance (1 : ZMod 4) = 2 := by
    rw [cycleDistance_one (by decide), cycleGap_cos, Nat.cast_ofNat,
      show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two]
    norm_num
  refine ⟨h, (cycleDistance_neg (by decide) _).trans h, ?_⟩
  rw [cycleDistance_cos, show (2 : ZMod 4).val = 2 by decide, Nat.cast_ofNat, Nat.cast_ofNat,
    show 2 * (2 * (π / 4)) = π by ring, cos_pi]
  norm_num

theorem cycle_four_classes (hm : m = 4) (k : ZMod m) :
    (cycleDistance k = 2 ↔ k = 1 ∨ k = -1) ∧ (cycleDistance k = 4 ↔ k = 1 + 1) := by
  subst m
  have cases : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = -1 ∨ t = 2 := by decide
  obtain ⟨h1, h3, h2⟩ := cycle_four_chords
  have h0 : cycleDistance (0 : ZMod 4) = 0 := by simp [cycleDistance, cyclePhase_zero]
  rcases cases k with rfl | rfl | rfl | rfl
  · rw [h0]
    norm_num
    decide
  · rw [h1]
    norm_num
    decide
  · rw [h3]
    norm_num
    decide
  · rw [h2]
    norm_num
    decide

/-- R73. Dla każdej czteropunktowej osi CRT i każdej żywej wskazówki
sam pomiar interwału Q identyfikuje parę sąsiadów i przeciwległy wierzchołek. -/
theorem axis_four_classification (hn : n ≠ 0) (p : Factors n) (hm : side p = 4)
    (u : SeedPair) (live : blochC u ≠ 0) (j : ℕ) (x : ZMod n) (hf : AxisFrozen hn p x) :
    (observed u j x = 2 * ‖blochC u‖ ^ 2 ↔
      x = (axisStride p : ZMod n) ∨ x = -(axisStride p : ZMod n)) ∧
    (observed u j x = 4 * ‖blochC u‖ ^ 2 ↔ x = 2 * (axisStride p : ZMod n)) := by
  obtain ⟨k, rfl⟩ := (frozen_iff_axisPoint hn p x).mp hf
  have nz := pow_ne_zero 2 (norm_ne_zero_iff.mpr live)
  rw [measured_any, cycleDistance_axisPoint hn, mul_left_inj' nz, mul_left_inj' nz,
    two_mul (axisStride p : ZMod n), ← axisPoint_one, ← axisPoint_neg, ← axisPoint_add,
    (axisPoint_injective hn p).eq_iff, (axisPoint_injective hn p).eq_iff,
    (axisPoint_injective hn p).eq_iff]
  exact cycle_four_classes hm k

/-- R73. Kwadrat cięciwy odczytu C po k krokach F od chwili j na czterech fazach. -/
def fourDialChord (u : SeedPair) (j k : ℕ) : ℝ :=
  ‖blochC ((F (π / 4))^[j + k] u) - blochC ((F (π / 4))^[j] u)‖ ^ 2

/-- R73. Pomiar samej wskazówki F odtwarza interwał orbity Q,
nawet jeśli pełny interwał F jest inny. -/
theorem fourDialChord_eq (u : SeedPair) (j : ℕ) (x : ZMod 4) :
    fourDialChord u j x.val = observed u j x := by
  rw [observed_dial_F, Nat.cast_ofNat, fourDialChord]

/-- R73. Przy C różnym od zera oba sąsiednie wierzchołki dają `2‖C‖²`,
a przeciwległy daje ściśle większe `4‖C‖²`. Wynik dotyczy projekcji na C. -/
theorem four_phase_chords (u : SeedPair) (live : blochC u ≠ 0) (j : ℕ) :
    fourDialChord u j 1 = 2 * ‖blochC u‖ ^ 2 ∧
    fourDialChord u j 3 = 2 * ‖blochC u‖ ^ 2 ∧
    fourDialChord u j 2 = 4 * ‖blochC u‖ ^ 2 ∧
    fourDialChord u j 1 < fourDialChord u j 2 := by
  obtain ⟨h1, h3, h2⟩ := cycle_four_chords
  have h (x : ZMod 4) : fourDialChord u j x.val = cycleDistance x * ‖blochC u‖ ^ 2 :=
    (fourDialChord_eq u j x).trans (measured_any u j x)
  have a := h 1
  have b := h (-1)
  have c := h 2
  rw [h1, show (1 : ZMod 4).val = 1 by decide] at a
  rw [h3, show (-1 : ZMod 4).val = 3 by decide] at b
  rw [h2, show (2 : ZMod 4).val = 2 by decide] at c
  refine ⟨a, b, c, ?_⟩
  rw [a, c]
  exact mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr live))

/-- R73. Jeden krok F dodaje do cięciwy tarczy wkład z odbicia X. -/
theorem full_F_correction (w : ℝ) (u : SeedPair) :
    scalarInterval u (F w u) = ‖blochC (F w u) - blochC u‖ ^ 2 + 4 * blochX u ^ 2 := by
  have h := chord_interval u (F w u)
  rw [chordSq, F_negates_blochX, F_preserves_normSq, norm_sub_rev (blochC u)] at h
  linarith

theorem four_phase_F_second (u : SeedPair) : distF (π / 4) u 2 = fourDialChord u 0 2 := by
  change scalarInterval u (F (π / 4) (F (π / 4) u)) =
    ‖blochC (F (π / 4) (F (π / 4) u)) - blochC u‖ ^ 2
  rw [F_twice, clock_chord_interval]

/-- R73. Na czterech fazach pełny interwał F może dać remis przy różnych
cięciwach C. Dokładny warunek remisu to `2 X² = ‖C‖²`. -/
theorem four_phase_F_contrast (u : SeedPair) (live : blochC u ≠ 0) :
    fourDialChord u 0 1 < fourDialChord u 0 2 ∧
      (distF (π / 4) u 1 = distF (π / 4) u 2 ↔ 2 * blochX u ^ 2 = ‖blochC u‖ ^ 2) := by
  obtain ⟨h1, _, h2, hlt⟩ := four_phase_chords u live 0
  have eq1 : distF (π / 4) u 1 = fourDialChord u 0 1 + 4 * blochX u ^ 2 :=
    full_F_correction (π / 4) u
  have eq2 := four_phase_F_second u
  refine ⟨hlt, ?_⟩
  rw [eq1, eq2, h1, h2]
  constructor <;> intro h <;> linarith

/-- R73. Świadek z bazy SEED ma pełne interwały F równe 8/3, chociaż
sama tarcza daje odpowiednio 4/3 i 8/3. -/
theorem four_phase_tie_witness :
    ∃ u : SeedPair, normSq u = 1 ∧ blochC u ≠ 0 ∧
      distF (π / 4) u 1 = 8 / 3 ∧ distF (π / 4) u 2 = 8 / 3 ∧
      fourDialChord u 0 1 = 4 / 3 ∧ fourDialChord u 0 2 = 8 / 3 := by
  obtain ⟨u, hu, _, h, _⟩ := clock_12_and_60
  have hx : 3 * blochX u ^ 2 = 1 := by
    apply (one_archive 1 (by decide) u hu).mp
    simpa only [Nat.cast_one, mul_one, Nat.mul_one] using h
  have hr := bloch_radius_identity u
  rw [hu] at hr
  have hc : ‖blochC u‖ ^ 2 = 2 / 3 := by linarith
  have live : blochC u ≠ 0 := by
    intro dead
    rw [dead, norm_zero] at hc
    norm_num at hc
  have tie := (four_phase_F_contrast u live).2.mpr (by linarith)
  obtain ⟨h1, _, h2, _⟩ := four_phase_chords u live 0
  have eq2 := four_phase_F_second u
  refine ⟨u, hu, live, ?_⟩
  rw [tie, eq2, h1, h2, hc]
  norm_num

/-! ## Kontrola aksjomatów -/

#print axioms turns_floor_iff
#print axioms full_turns_remainder
#print axioms return_time_iff
#print axioms least_return_iff_zmultiples
#print axioms sampleState
#print axioms sample_dial_formula
#print axioms sample_dial_return_iff
#print axioms sample_half_turn
#print axioms sample_period_shift
#print axioms sample_pair_return_iff
#print axioms resampled_Q
#print axioms primary_count
#print axioms hidden_prime
#print axioms hidden_prime_factors
#print axioms arbitrary_hidden_directions
#print axioms no_unclocked_decoder
#print axioms no_unclocked_factor_decoder
#print axioms chart_60
#print axioms crtJump60
#print axioms geometricJump60
#print axioms crtJump60_coordinates
#print axioms axes60
#print axioms chart60Equiv
#print axioms chart60_jump
#print axioms jumpEdge60
#print axioms chart60_edge_iff
#print axioms chart60GraphIso
#print axioms chart60_inverse_edge_iff
#print axioms chart60_neighbors_iff
#print axioms Separated
#print axioms Accessible
#print axioms separated_origin_bound
#print axioms accessible_iff_image_nhds
#print axioms event_linear_vanishes
#print axioms event_injective_of_bound
#print axioms separated_deriv_injective
#print axioms accessible_deriv_surjective
#print axioms regular_deriv_bijective
#print axioms regular_iff
#print axioms SpaceTime
#print axioms spaceTime_finrank
#print axioms seedPair_finrank
#print axioms two_amplitudes
#print axioms oriented_period
#print axioms cyclePhase
#print axioms cycleDistance
#print axioms cycleGap
#print axioms axisRot_exp
#print axioms phaseStep_pow_rot
#print axioms cyclePhase_zero
#print axioms cyclePhase_natCast
#print axioms cyclePhase_add
#print axioms cyclePhase_norm
#print axioms cyclePhase_neg
#print axioms cyclePhase_eq_one
#print axioms cycleDistance_neg
#print axioms cycleDistance_pos_iff
#print axioms axis_unit_chord
#print axioms cycleDistance_re
#print axioms cycleDistance_cos
#print axioms cycleDistance_one
#print axioms cycleGap_pos
#print axioms cycleGap_cos
#print axioms cycle_half_angle_le
#print axioms cycleGap_strict
#print axioms cycleDistance_strict_half
#print axioms cycle_minimum
#print axioms clock_chord_interval
#print axioms Q_interval_phase
#print axioms equal_dials
#print axioms axis_Q_dial
#print axioms axis_Q_norm
#print axioms observed
#print axioms observed_dial_F
#print axioms measured_any
#print axioms observed_natCast
#print axioms observed_pos_iff
#print axioms observed_dead
#print axioms axisStride
#print axioms axisGap
#print axioms axisSide_dvd
#print axioms axisSide_ge_two
#print axioms axisSide_pos
#print axioms axisStride_mul_side
#print axioms axisStride_pos
#print axioms axisGap_pos
#print axioms axisSide_coprime
#print axioms other_side_dvd_stride
#print axioms axisPoint
#print axioms axisPoint_val
#print axioms axisPoint_injective
#print axioms axisPoint_zero
#print axioms axisPoint_one
#print axioms axisPoint_natCast
#print axioms axisPoint_add
#print axioms axisPoint_neg
#print axioms cyclePhase_axisPoint
#print axioms cycleDistance_axisPoint
#print axioms AxisFrozen
#print axioms frozen_at
#print axioms axis_beam_coord
#print axioms frozen_iff_beam
#print axioms frozen_iff_dvd
#print axioms frozen_iff_axisPoint
#print axioms frozen_stride
#print axioms other_beam_kills
#print axioms split_frozen_iff
#print axioms complete_frozen_iff
#print axioms gap_distance
#print axioms metric_spectrum
#print axioms axisStride_ne_zero
#print axioms axis_distance_minimum
#print axioms IsAxisNear
#print axioms nearest
#print axioms nearest_any
#print axioms nearest_complete
#print axioms axis_signs_coincide
#print axioms axisStride_phase
#print axioms directed
#print axioms cycleSecondDiff
#print axioms cycleSecondDiff_apply
#print axioms cycleMode
#print axioms axisOp
#print axioms channel
#print axioms cycleMode_zero
#print axioms cycleMode_ne_zero
#print axioms cycleDistance_complex
#print axioms cycleMode_response
#print axioms cycleMode_eigenvector
#print axioms cycle_orthogonality
#print axioms cycle_reconstruction
#print axioms cycleMode_separates
#print axioms cycle_sum_shift
#print axioms cycle_diff_swap
#print axioms cycle_spectrum_iff
#print axioms cycle_first_gap
#print axioms axis_first_gap
#print axioms metric_first_eigenvalue
#print axioms channel_axisPoint
#print axioms channel_zero
#print axioms axis_channel
#print axioms axis_first_harmonic
#print axioms channel_return_iff
#print axioms clockL
#print axioms clockL_channel
#print axioms calibrated_channels
#print axioms unique_positive_weights
#print axioms axisGap_injective
#print axioms no_equal_weights
#print axioms measured_weights
#print axioms weights_from_intervals
#print axioms cycle_four_chords
#print axioms cycle_four_classes
#print axioms axis_four_classification
#print axioms fourDialChord
#print axioms fourDialChord_eq
#print axioms four_phase_chords
#print axioms full_F_correction
#print axioms four_phase_F_second
#print axioms four_phase_F_contrast
#print axioms four_phase_tie_witness

end SeedCore.L1_AxisSamplingAndDimension
end
