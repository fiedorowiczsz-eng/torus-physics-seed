import SeedCore.L0_Abstract
import SeedCore.L0_RayActionAndPhaseSymmetry
import SeedCore.L5_BargmannPhaseAndBlochFiber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fala 31A · L5 · Dyskretność ładunku, faza Bargmanna i ograniczenia Koidego

## R56 i R65 · Dyskretność ładunku i trzecie odniesienie fazowe

Używamy pary `SeedPair`, iloczynu `pairInner` (antyliniowego w pierwszym argumencie)
oraz `triangle` i `direction` warstwy L0. Łącze skierowane od `u` do `v` występuje
w prądzie ze sprzężeniem, zgodnie z konwencją `current_eq_seed`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BargmannTriangleAndKoideNoGo

open SeedCore.L0_Seed
open SeedCore.L0_Abstract (su2Step)
open SeedCore.L0_RayActionAndPhaseSymmetry (direction det3 triangle triple_volume)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge (pairInner pairInner_conj pairInner_self pairInner_smul_left
  pairInner_smul_right)
open SeedCore.L5_MonopoleChargeBianchi
open SeedCore.L5_BlochHiggsJackiwRebbi (blochHiggs)
open SeedCore.L5_BargmannPhaseAndBlochFiber (blochHiggs_eq_iff_hopf_phase)

/-! ### R56 · Ścisły próg jedności -/

/-- R56. Dwie liczby całkowite w tej samej jednostce, odległe o mniej niż jeden, są równe.
Ten lemat arytmetyczny nie dowodzi fizycznej bariery energetycznej ani nie rozwiązuje K01.
Dla dynamiki trzeba osobno wykazać całkowitość ładunku i ograniczyć zmianę na każdym kroku. -/
theorem int_eq_of_abs_sub_lt_one (m n : ℤ) (h : |(m : ℝ) - (n : ℝ)| < 1) : m = n := by
  apply sub_eq_zero.mp
  apply Int.abs_lt_one_iff.mp
  exact_mod_cast h

/-- R56. Na tej samej siatce i w tej samej komórce całkowitość z L5 daje równość
ładunków pod osobnym, ścisłym założeniem o ich różnicy. -/
theorem lattice_charge_eq_of_gap_lt_one {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
    (A B : LinkArray n) (x : Sites n)
    (h : |latticeMonopoleCharge A x - latticeMonopoleCharge B x| < 1) :
    latticeMonopoleCharge A x = latticeMonopoleCharge B x := by
  obtain ⟨p, hp⟩ := latticeMonopoleCharge_isInt A x
  obtain ⟨q, hq⟩ := latticeMonopoleCharge_isInt B x
  rw [hp, hq] at h ⊢
  rw [int_eq_of_abs_sub_lt_one p q h]

/-! ### R65 · Przygotowanie łącza z dwóch stanów -/

/-- R65. Prąd na jednej skierowanej krawędzi w normalizacji L3–L5. -/
def out (k : ℝ) (U : ℂ) (u v : SeedPair) : ℝ := 2 * k * seedLinkCurrent (star U) u v

/-- R65. Sprzężenie łącza i czynnik `2k` wynikają z konwencji SEED. -/
theorem out_eq_im (k : ℝ) (U : ℂ) (u v : SeedPair) :
    out k U u v = 2 * k * (star U * pairInner u v).im := by
  unfold out seedLinkCurrent pairInner
  congr 2
  ring

/-- R65. Odwrócenie krawędzi wraz ze sprzężeniem łącza odwraca znak prądu. -/
theorem out_reverse (k : ℝ) (U : ℂ) (u v : SeedPair) :
    out k (star U) v u = -out k U u v := by
  rw [out, out, seedLinkCurrent_reverse, mul_neg]

/-- R65. Reguła dwóch wejść jest naturalna względem wspólnej zmiany ramki `SU(2)`,
kowariantna względem niezależnych faz końców i symetryczna hermitowsko.
Nie zakładamy postaci funkcji, warunku rzeczywistości ani zerowania prądu.
Dopuszczamy również zera, w szczególności przy prostopadłych stanach. -/
structure Rule (F : SeedPair → SeedPair → ℂ) : Prop where
  natural : ∀ a c : ℂ, a * star a + c * star c = 1 → ∀ u v : SeedPair,
    F (su2Step a c u) (su2Step a c v) = F u v
  phase : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ∀ u v : SeedPair,
    F (a • u) (b • v) = star a * b * F u v
  reverse : ∀ u v : SeedPair, F v u = star (F u v)

/-- R65. W ramce jednostkowego p pierwsza współrzędna jest iloczynem
hermitowskim, druga klinem. Współczynniki wchodzą do macierzy wierszami. -/
def basis (p v : SeedPair) : SeedPair := (pairInner p v, canonicalWedge p v)

theorem basis_step (p v : SeedPair) :
    basis p v = su2Step (star p.1) (-p.2) v := by
  apply Prod.ext <;>
    simp only [basis, su2Step, L0_Abstract.linearStep, pairInner, canonicalWedge, star_neg,
      star_star, neg_neg]
  ring

theorem basis_unit (p : SeedPair) :
    normSq p = 1 ↔ star p.1 * star (star p.1) + (-p.2) * star (-p.2) = 1 := by
  rw [star_star, star_neg, neg_mul_neg, mul_comm p.2]
  change normSq p = 1 ↔ pairInner p p = 1
  rw [pairInner_self, Complex.ofReal_eq_one]

/-- R65. Równoważność dwóch opisów całej klasy reguł. Zachowujemy trzy warunki
gauge, common i reverse. Zmiana ramki bazowej przebiega całe SU(2). -/
theorem rule_iff_frame (F : SeedPair → SeedPair → ℂ) :
    Rule F ↔
      (∀ a b : ℂ, ∀ u v : SeedPair, ‖a‖ = 1 → ‖b‖ = 1 →
        F (a • u) (b • v) = b * F u v * star a) ∧
      (∀ p u v : SeedPair, normSq p = 1 →
        F (basis p u) (basis p v) = F u v) ∧
      (∀ u v, F v u = star (F u v)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, h.reverse⟩
    · intro a b u v ha hb
      rw [h.phase a b ha hb]
      ring
    · intro p u v hp
      rw [basis_step, basis_step, h.natural _ _ ((basis_unit p).mp hp)]
  · rintro ⟨gauge, common, reverse⟩
    refine ⟨?_, ?_, reverse⟩
    · intro a c h u v
      have hp : normSq (star a, -c) = 1 := (basis_unit _).mpr (by simpa using h)
      simpa only [basis_step, star_star, neg_neg] using common _ u v hp
    · intro a b ha hb u v
      rw [gauge a b u v ha hb]
      ring

/-- R65. Wspólny obrót ramki z L0 zachowuje cały zespolony iloczyn Grama. -/
lemma pairInner_su2Step (a c : ℂ) (hac : a * star a + c * star c = 1) (u v : SeedPair) :
    pairInner (su2Step a c u) (su2Step a c v) = pairInner u v := by
  simp only [su2Step, L0_Abstract.linearStep, pairInner, star_add, star_mul, star_neg, star_star]
  linear_combination (star u.1 * v.1 + star u.2 * v.2) * hac

/-- R65. Naturalność względem każdej wspólnej izometrii hermitowskiej wystarcza
do pola `natural` reguły. Pozostałe warunki opisują obie fazy i odwrócenie. -/
theorem rule_of_isometry {F : SeedPair → SeedPair → ℂ}
    (hn : ∀ g : SeedPair → SeedPair, (∀ x y, pairInner (g x) (g y) = pairInner x y) →
      ∀ u v, F (g u) (g v) = F u v)
    (hp : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ∀ u v : SeedPair,
      F (a • u) (b • v) = star a * b * F u v)
    (hr : ∀ u v, F v u = star (F u v)) : Rule F :=
  ⟨fun a c hac => hn _ (pairInner_su2Step a c hac), hp, hr⟩

/-- R65. Również naturalność sformułowana przez równość pełnych danych Grama
(obu norm i zespolonego iloczynu) wystarcza do zastosowania przeszkody. -/
theorem rule_of_gram {F : SeedPair → SeedPair → ℂ}
    (hn : ∀ u v x y, normSq u = normSq x → normSq v = normSq y →
      pairInner u v = pairInner x y → F u v = F x y)
    (hp : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ∀ u v : SeedPair,
      F (a • u) (b • v) = star a * b * F u v)
    (hr : ∀ u v, F v u = star (F u v)) : Rule F := by
  refine rule_of_isometry ?_ hp hr
  intro g hg u v
  have hs (x : SeedPair) : normSq (g x) = normSq x := by
    apply Complex.ofReal_injective
    rw [← pairInner_self, ← pairInner_self, hg]
  exact hn _ _ _ _ (hs u) (hs v) (hg u v)

/-- R65. Naturalność daje postać w ramce pierwszego stanu. Drugie wejście
ma wtedy współrzędne `⟨u,v⟩` i `Ω(u,v)`, bez dzielenia przez którąkolwiek z nich. -/
lemma rule_frame {F : SeedPair → SeedPair → ℂ} (h : Rule F)
    (u v : SeedPair) (hu : normSq u = 1) :
    F u v = F (1, 0) (pairInner u v, canonicalWedge u v) := by
  have pair := ((rule_iff_frame F).mp h).2.1 u u v hu
  simpa only [basis, pairInner_self, hu, Complex.ofReal_one, wedge_self_zero] using pair.symm

/-- R65. Istnieje para faz zamieniająca role obu końców z zachowaniem
iloczynu Grama i klina. Tożsamość polarna działa także dla `z = 0`. -/
lemma exchange_phase (z : ℂ) : ∃ q : ℂ, ‖q‖ = 1 ∧ -(q ^ 2) * star z = z := by
  let p := rot z.arg
  have hp : star p * p = 1 := rot_star_mul_self _
  have hn : ‖p‖ = 1 := by
    have hs : ‖p‖ ^ 2 = 1 := rot_norm_sq_eq_one _
    nlinarith [norm_nonneg p]
  have hz : (‖z‖ : ℂ) * p = z := by
    unfold p
    rw [Bridges.Condense_SEED04_ClockAndTurn_Bridge.rot_eq_exp]
    exact Complex.norm_mul_exp_arg_mul_I z
  refine ⟨Complex.I * p, by rw [norm_mul, Complex.norm_I, hn, one_mul], ?_⟩
  rw [mul_pow, Complex.I_sq, neg_one_mul, neg_neg, ← hz, star_mul]
  have hs : star (‖z‖ : ℂ) = (‖z‖ : ℂ) := Complex.conj_ofReal _
  rw [hs]
  linear_combination (‖z‖ : ℂ) * p * hp

/-- R65. Dla stanów jednostkowych wspólna zmiana ramki, kowariancja fazowa
i odwrócenie wymuszają rzeczywistość względnego iloczynu. -/
lemma rule_relative_real {F : SeedPair → SeedPair → ℂ} (h : Rule F) (u v : SeedPair)
    (hu : normSq u = 1) (hv : normSq v = 1) :
    (star (F u v) * pairInner u v).im = 0 := by
  obtain ⟨q, hq, hqg⟩ := exchange_phase (pairInner u v)
  have hc : star q * q = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hq]
    norm_num
  have hs : normSq (star q • v) = 1 := by
    simp only [normSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul, norm_star, hq, one_mul]
    exact hv
  have hg : pairInner (star q • v) ((-q) • u) = pairInner u v := by
    rw [pairInner_smul_left, star_star, pairInner_smul_right, ← pairInner_conj, ← mul_assoc,
      mul_neg, ← sq, hqg]
  have hw : canonicalWedge (star q • v) ((-q) • u) = canonicalWedge u v := by
    simp only [canonicalWedge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (u.1 * v.2 - u.2 * v.1) * hc
  have hf : F u v = -(q ^ 2) * star (F u v) := by
    calc
      F u v = F (star q • v) ((-q) • u) := by
        rw [rule_frame h u v hu, rule_frame h _ _ hs, hg, hw]
      _ = _ := by
        rw [h.phase _ _ ((norm_star q).trans hq) ((norm_neg q).trans hq),
          h.reverse u v, star_star, mul_neg, ← sq]
  apply Complex.conj_eq_iff_im.mp
  change star (star (F u v) * pairInner u v) = _
  rw [star_mul, star_star]
  linear_combination star (pairInner u v) * hf + star (F u v) * hqg

/-- R65. Każda reguła dwóch wejść z klasy `Rule` wygasza prąd dla dwóch
stanów jednostkowych. Pozostawienie stałego łącza `U = 1` jest innym przygotowaniem. -/
theorem two_site_obstruction {F : SeedPair → SeedPair → ℂ} (h : Rule F)
    (k : ℝ) (u v : SeedPair) (hu : normSq u = 1) (hv : normSq v = 1) :
    out k (F u v) u v = 0 := by
  rw [out_eq_im, rule_relative_real h u v hu hv, mul_zero]

/-! ### R65 · Łącze bezpośrednie i droga przez trzeci stan -/

/-- R65. Kierunek liczby zespolonej. Wartość techniczna w zerze wynosi zero,
więc interpretacja jako łącza jednostkowego wymaga nieznikania mianownika. -/
def dir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- R65. Normalizacja daje łącze jednostkowe dokładnie poza zerem. -/
lemma dir_unit_iff (z : ℂ) : ‖dir z‖ = 1 ↔ ‖z‖ ≠ 0 := by
  rw [dir, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
  exact ⟨fun h hz => by rw [hz, div_zero] at h; exact zero_ne_one h, div_self⟩

/-- R65. Sprzężenie i normalizacja komutują. -/
lemma dir_star (z : ℂ) : dir (star z) = star (dir z) := by
  simp only [dir, star_div₀, Complex.star_def, Complex.norm_conj, Complex.conj_ofReal]

/-- R65. Wyrównanie bezpośrednie przez fazę iloczynu Grama spełnia wszystkie
warunki `Rule`. W szczególności klasa zawiera regułę niezerową na przekątnej jednostkowej. -/
theorem direct_rule : Rule (fun u v => dir (pairInner u v)) := by
  apply rule_of_isometry
  · intro g hg u v
    rw [hg]
  · intro a b ha hb u v
    rw [pairInner_smul_left, pairInner_smul_right, ← mul_assoc, dir, dir,
      norm_mul, norm_mul, norm_star, ha, hb, one_mul, one_mul, mul_div_assoc]
  · intro u v
    rw [← pairInner_conj, dir_star]

/-- R65. Alternatywny transport `u → w → v` złożony z dwóch iloczynów Grama. -/
def via (u v w : SeedPair) : ℂ := pairInner u w * pairInner w v

/-- R65. Niezerowy mianownik oznacza dokładnie brak ortogonalności
na obu krawędziach drogi pośredniej. -/
theorem via_norm_ne_zero_iff (u v w : SeedPair) :
    ‖via u v w‖ ≠ 0 ↔ pairInner u w ≠ 0 ∧ pairInner w v ≠ 0 := by
  rw [norm_ne_zero_iff, via, mul_ne_zero_iff]

/-- R65. Zamknięcie drogi przez sprzężenie daje dodatnią orientację cyklu
`u → v → w → u`, czyli dokładnie niezmiennik Bargmanna z L0. -/
theorem via_product (u v w : SeedPair) :
    star (via u v w) * pairInner u v = triangle u v w := by
  rw [via, star_mul, pairInner_conj, pairInner_conj]
  change pairInner v w * pairInner w u * pairInner u v =
    pairInner u v * pairInner v w * pairInner w u
  ring

/-- R65. Przy niezależnych zmianach faz na wierzchołkach faza pośrednika
znika z iloczynu. Końce przekształcają się jak w łączu bezpośrednim. -/
lemma via_phase (a b c : ℂ) (hc : ‖c‖ = 1) (u v w : SeedPair) :
    via (a • u) (b • v) (c • w) = star a * b * via u v w := by
  have hc' : star c * c = 1 := by rw [Complex.star_def, Complex.conj_mul', hc]; norm_num
  simp only [via, pairInner_smul_left, pairInner_smul_right]
  linear_combination star a * b * pairInner u w * pairInner w v * hc'

/-- R65. Cały zespolony iloczyn trójkątny jest niezmienniczy względem trzech
niezależnych faz. Równość obowiązuje także przy znikających iloczynach krawędziowych. -/
theorem triangle_phase_invariant (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (u v w : SeedPair) : triangle (a • u) (b • v) (c • w) = triangle u v w := by
  have hp : star (star a * b) * (star a * b) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_mul, Complex.norm_conj, ha, hb]
    norm_num
  rw [← via_product, ← via_product, via_phase _ _ _ hc, pairInner_smul_left, pairInner_smul_right,
    star_mul]
  linear_combination star (via u v w) * pairInner u v * hp

/-- R65. Równość trzech pól Higgsa wystarcza do równości niezmienników.
Przejście do faz odbywa się przez `blochHiggs_eq_iff_hopf_phase` warstwy L5. -/
theorem triangle_determined_by_blochHiggs {u v w u' v' w' : SeedPair}
    (hu : blochHiggs u = blochHiggs u') (hv : blochHiggs v = blochHiggs v')
    (hw : blochHiggs w = blochHiggs w') : triangle u' v' w' = triangle u v w := by
  obtain ⟨a, rfl⟩ := (blochHiggs_eq_iff_hopf_phase _ _).mp hu
  obtain ⟨b, rfl⟩ := (blochHiggs_eq_iff_hopf_phase _ _).mp hv
  obtain ⟨c, rfl⟩ := (blochHiggs_eq_iff_hopf_phase _ _).mp hw
  have h (t : ℝ) : ‖rot t‖ = 1 := by nlinarith [rot_norm_sq_eq_one t, norm_nonneg (rot t)]
  exact triangle_phase_invariant _ _ _ (h a) (h b) (h c) u v w

/-- R65. Względny iloczyn dla łącza jednostkowego to iloczyn trójkątny
podzielony przez dodatnią długość drogi pośredniej. -/
lemma normalized_via_product (u v w : SeedPair) (h : ‖via u v w‖ ≠ 0) :
    star (dir (via u v w)) * pairInner u v = triangle u v w / (‖via u v w‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr h)).mpr
  rw [← via_product, dir, star_div₀, show star (‖via u v w‖ : ℂ) = (‖via u v w‖ : ℂ)
    from Complex.conj_ofReal _]
  field_simp [Complex.ofReal_ne_zero.mpr h]

/-- R65. Gdy wszystkie trzy iloczyny krawędziowe są niezerowe, względna faza
znormalizowanego łącza jest dokładnie argumentem niezmiennika Bargmanna. -/
theorem triangle_argument (u v w : SeedPair) (h : ‖via u v w‖ ≠ 0) (hg : pairInner u v ≠ 0) :
    triangle u v w ≠ 0 ∧
    (star (dir (via u v w)) * pairInner u v).arg = (triangle u v w).arg := by
  constructor
  · rw [← via_product]
    exact mul_ne_zero (star_ne_zero.mpr (norm_ne_zero_iff.mp h)) hg
  · rw [normalized_via_product u v w h, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
      Complex.arg_ofReal_mul (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) h.symm))]

/-- R65. Niezależne fazy trzech stanów zachowują dziedzinę normalizacji
i prąd. W szczególności nie zmieniają znaku odczytu. -/
theorem three_site_current_phase_invariant (k : ℝ) (u v w : SeedPair) (h : ‖via u v w‖ ≠ 0)
    (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖via (a • u) (b • v) (c • w)‖ ≠ 0 ∧
      out k (dir (via (a • u) (b • v) (c • w))) (a • u) (b • v) =
        out k (dir (via u v w)) u v := by
  have hn : ‖via (a • u) (b • v) (c • w)‖ = ‖via u v w‖ := by
    rw [via_phase _ _ _ hc, norm_mul, norm_mul, norm_star, ha, hb, one_mul, one_mul]
  have hn' := hn.trans_ne h
  refine ⟨hn', ?_⟩
  rw [out_eq_im, out_eq_im, normalized_via_product _ _ _ hn', normalized_via_product _ _ _ h,
    triangle_phase_invariant a b c ha hb hc, hn]

/-- R65. Prąd po normalizacji drogi `u → w → v`. Znak jest dodatni dla
wyznacznika w kolejności SEED `(X, Im C, Re C)`. Mianownik musi być niezerowy.
Nie jest potrzebna normalizacja spinorów. -/
theorem three_site_current (k : ℝ) (u v w : SeedPair) (h : ‖via u v w‖ ≠ 0) :
    out k (dir (via u v w)) u v =
      (k / 2) * det3 (direction u) (direction v) (direction w) / ‖via u v w‖ := by
  rw [out_eq_im, normalized_via_product u v w h, ← triple_volume, div_eq_mul_inv,
    ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

/-- R65. Zamiana końców z zachowaniem pośrednika sprzęga transport
i zmienia znak prądu. Jest to równość algebraiczna także dla technicznej wartości w zerze. -/
theorem three_site_reverse (k : ℝ) (u v w : SeedPair) :
    out k (dir (via v u w)) v u = -out k (dir (via u v w)) u v := by
  have hv : via v u w = star (via u v w) := by
    rw [via, via, star_mul, pairInner_conj, pairInner_conj]
  rw [hv, dir_star, out_reverse]

/-! ### R65 · Ślad rzutników i eksperyment dla trzech osi -/

open SeedCore.L0_SpinorLorentz (Mat2 spinorAct)
open SeedCore.L5_THooftProjectionAndDirac1D (blochProj blochProj_idempotent)
open SeedCore.L5_THooftProjectorAndResidualU1 (blochProj_plaquette_trace)

/-- R65. Ślad trzech rzutników Blocha to trójkąt podzielony przez iloczyn
kwadratów norm. W tożsamości plakietkowej z L5 powtarzamy ostatni wierzchołek
i skracamy jego rzutnik dzięki idempotentności. -/
theorem blochProj_triangle_trace {u v w : SeedPair}
    (hu : normSq u ≠ 0) (hv : normSq v ≠ 0) (hw : normSq w ≠ 0) :
    Matrix.trace (blochProj u * blochProj v * blochProj w) =
      triangle u v w / ((normSq u : ℂ) * (normSq v : ℂ) * (normSq w : ℂ)) := by
  have act (x : SeedPair) : spinorAct (1 : Mat2) x = x := by
    apply Prod.ext <;> simp [spinorAct, linearStep]
  have he := blochProj_plaquette_trace hu hv hw hw 1 1 1 1
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, act, pairInner_conj, pairInner_self] at he
  rw [Matrix.mul_assoc _ (blochProj w) (blochProj w), blochProj_idempotent hw] at he
  rw [he, show star (normSq w : ℂ) = (normSq w : ℂ) from Complex.conj_ofReal _]
  change _ = (pairInner u v * pairInner v w * pairInner w u) / _
  field_simp [Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hv,
    Complex.ofReal_ne_zero.mpr hw]

/-- R65. Jednostkowe stany na osiach `Z, X, Y` dają wyznacznik `+1` i niezerową
drogę pośrednią. Dla tych samych końców prąd wynosi `-k` przy `U = 1`, zero dla
każdej reguły dwuwęzłowej oraz `k` po użyciu trzeciego stanu. Odwrócenie zmienia znak. -/
theorem triangle_experiment (k : ℝ) :
    ∃ u v w : SeedPair, normSq u = 1 ∧ normSq v = 1 ∧ normSq w = 1 ∧
      direction u = (0, 0, 1) ∧ direction v = (1, 0, 0) ∧ direction w = (0, 1, 0) ∧
      triangle u v w = (1 + Complex.I) / 4 ∧ ‖via u v w‖ = 1 / 2 ∧
      out k 1 u v = -k ∧ (∀ F, Rule F → out k (F u v) u v = 0) ∧
      out k (dir (via u v w)) u v = k ∧ out k (dir (via v u w)) v u = -k := by
  let a : ℂ := ⟨1 / 2, -(1 / 2)⟩
  let b : ℂ := ⟨1 / 2, 1 / 2⟩
  let u : SeedPair := (1, 0)
  let v : SeedPair := (a, a)
  let w : SeedPair := (b, -a)
  have hu : normSq u = 1 := by norm_num [normSq, u]
  have hv : normSq v = 1 := by
    norm_num [normSq, v, a, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hw : normSq w = 1 := by
    norm_num [normSq, w, a, b, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have du : direction u = (0, 0, 1) := by norm_num [direction, blochX, blochC, u]
  have dv : direction v = (1, 0, 0) := by
    norm_num [direction, blochX, blochC, v, a, Complex.star_def, Complex.mul_re, Complex.mul_im]
  have dw : direction w = (0, 1, 0) := by
    norm_num [direction, blochX, blochC, w, a, b, Complex.star_def, Complex.mul_re, Complex.mul_im]
  have hp : via u v w = -Complex.I / 2 := by
    apply Complex.ext <;> norm_num [via, pairInner, u, v, w, a, b, Complex.star_def,
      Complex.mul_re, Complex.mul_im]
  have hn : ‖via u v w‖ = 1 / 2 := by rw [hp, norm_div]; norm_num
  have hj : out k (dir (via u v w)) u v = k := by
    rw [three_site_current k u v w (by rw [hn]; norm_num), du, dv, dw, hn]
    norm_num [det3]
    ring
  refine ⟨u, v, w, hu, hv, hw, du, dv, dw, ?_, hn, ?_,
    fun _ h => two_site_obstruction h k u v hu hv, hj, ?_⟩
  · rw [← via_product, hp]
    apply Complex.ext <;> norm_num [pairInner, u, v, a, Complex.star_def, Complex.mul_re,
      Complex.mul_im]
  · rw [out_eq_im]
    norm_num [pairInner, u, v, a]
    ring
  · rw [three_site_reverse, hj]

/-!
## 11.a–c · Ograniczenia relacji Koidego (no-go K11)

Badamy iloraz sumy kwadratów pierwiastków mas przez kwadrat ich sumy.
Najpierw ograniczamy rodzinę wejściową do próbek kosinusa. Następnie
dopuszczamy dowolne dodatnie dane początkowe. Zmiana dziedziny zmienia
wnioski o liczbie składników. Nie wyprowadzamy widma mas ani liczby pokoleń.
-/

open Real

/-! ### 11.a · Przekroje rodziny kosinusowej -/

/-- 11.a · Pierwiastek masy w zadanej rodzinie SID. Dodatniość sprawdzamy osobno. -/
def uKoide (N : ℕ) (a δ : ℝ) (k : Fin N) : ℝ :=
  a * (1 + √2 * cos (δ + 2 * π * k.val / N))

/-- 11.a · Iloraz obliczany z całej rodziny próbek. -/
def ratio (N : ℕ) (a δ : ℝ) : ℝ :=
  (∑ k, (uKoide N a δ k) ^ 2) / (∑ k, uKoide N a δ k) ^ 2

/-- 11.a · Dopuszczalność wymaga ściśle dodatnich pierwiastków i badanej relacji. -/
def fits (N : ℕ) (a δ : ℝ) : Prop :=
  (∀ k, 0 < uKoide N a δ k) ∧ ratio N a δ = 2/3

/-- 11.a · Harmoniczne o numerach od 1 do N−1 mają sumę zero dla każdej fazy.
Różnice kolejnych sinusów sumują się do zera po pełnych obiegach. -/
lemma cos_grid_sum {N m : ℕ} (hm : 0 < m) (hmN : m < N) (δ : ℝ) :
    (∑ k : Fin N, cos (m * (δ + 2 * π * k.val / N))) = 0 := by
  let d : ℝ := π * m / N
  let θ (k : ℕ) : ℝ := m * (δ + 2 * π * k / N)
  let f (k : ℕ) : ℝ := sin (θ k - d)
  have hn : (0 : ℝ) < N := by exact_mod_cast hm.trans hmN
  have hd : 0 < d := by unfold d; positivity
  have hπ : d < π := by
    rw [show d = π * m / N from rfl, div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hmN) pi_pos
  have hs : 0 < sin d := sin_pos_of_pos_of_lt_pi hd hπ
  have hstep (k : ℕ) : 2 * sin d * cos (θ k) = f (k + 1) - f k := by
    have e : θ (k + 1) - d = θ k + d := by
      simp only [θ, d, Nat.cast_add, Nat.cast_one]
      ring
    unfold f
    rw [e, sin_add, sin_sub]
    ring
  have hend : f N = f 0 := by
    unfold f
    rw [show θ N - d = θ 0 - d + m * (2 * π) by
      simp only [θ, Nat.cast_zero, mul_zero, zero_div, add_zero]
      field_simp
      ring]
    exact sin_add_nat_mul_two_pi _ _
  change (∑ k : Fin N, cos (θ k.val)) = 0
  rw [Fin.sum_univ_eq_sum_range (fun k => cos (θ k))]
  apply mul_left_cancel₀ (show 2 * sin d ≠ 0 by positivity)
  rw [mul_zero, Finset.mul_sum]
  simp_rw [hstep]
  rw [Finset.sum_range_sub, hend, sub_self]

/-- 11.a · Dla N ≥ 3 pierwsza i druga harmoniczna znikają w sumach.
Oba momenty są wówczas niezależne od fazy. -/
lemma koide_moments {N : ℕ} (hn : 2 < N) (a δ : ℝ) :
    (∑ k, uKoide N a δ k) = N * a ∧
    (∑ k, (uKoide N a δ k) ^ 2) = 2 * N * a ^ 2 := by
  let θ (k : Fin N) : ℝ := δ + 2 * π * k.val / N
  have h₁ : (∑ k, cos (θ k)) = 0 := by
    simpa only [θ, Nat.cast_one, one_mul] using
      cos_grid_sum (m := 1) (by decide) (by omega : 1 < N) δ
  have h₂ : (∑ k, cos (2 * θ k)) = 0 := by
    simpa only [θ, Nat.cast_ofNat] using cos_grid_sum (by decide) hn δ
  have hsq (k : Fin N) : (uKoide N a δ k) ^ 2 =
      a ^ 2 * (2 + 2 * √2 * cos (θ k) + cos (2 * θ k)) := by
    change (a * (1 + √2 * cos (θ k))) ^ 2 = _
    rw [cos_two_mul]
    linear_combination a ^ 2 * cos (θ k) ^ 2 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · change (∑ k, a * (1 + √2 * cos (θ k))) = _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, h₁]
    simp [mul_comm]
  · simp_rw [hsq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h₁, h₂]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- 11.a · no-go K11. Dla N ≥ 3 iloraz wynosi 2/N przy każdej fazie.
Dodatniość próbek jest odrębnym warunkiem. -/
theorem ratio_many {N : ℕ} (hn : 2 < N) (a δ : ℝ) (ha : 0 < a) :
    ratio N a δ = 2 / (N : ℝ) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨h₁, h₂⟩ := koide_moments hn a δ
  rw [ratio, h₁, h₂]
  field_simp

/-- 11.a · Dwie próbki leżą naprzeciwko siebie na okręgu faz. -/
lemma koide_pair (a δ : ℝ) :
    uKoide 2 a δ 0 = a * (1 + √2 * cos δ) ∧
    uKoide 2 a δ 1 = a * (1 - √2 * cos δ) := by
  constructor
  · simp [uKoide]
  · simp only [uKoide, Fin.val_one, Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [show 2 * π / 2 = π by ring, cos_add_pi]
    ring

/-- 11.a · no-go K11. Przy N = 2 druga harmoniczna pozostaje w ilorazie.
Faza zerowa daje 3/2, a zmiana fazy pozwala osiągnąć 2/3. -/
theorem ratio_two (a δ : ℝ) (ha : 0 < a) :
    ratio 2 a δ = 1/2 + cos δ ^ 2 := by
  obtain ⟨h₀, h₁⟩ := koide_pair a δ
  rw [ratio, Fin.sum_univ_two, Fin.sum_univ_two, h₀, h₁,
    show a * (1 + √2 * cos δ) + a * (1 - √2 * cos δ) = 2 * a by ring,
    div_eq_iff (by positivity)]
  linear_combination 2 * a ^ 2 * cos δ ^ 2 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- 11.a · no-go K11. Konkretny świadek dla N = 2 ma oba pierwiastki dodatnie.
Faza służy wykazaniu istnienia w zadanej rodzinie. -/
theorem two_phase_witness (a : ℝ) (ha : 0 < a) :
    fits 2 a (arccos (√(1/6))) := by
  have hc : cos (arccos (√(1/6))) = √(1/6) :=
    cos_arccos (by linarith [sqrt_nonneg (1/6)]) (sqrt_le_one.mpr (by norm_num))
  have hs : (√2 * √(1/6)) ^ 2 = 1/3 := by
    rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro k
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [(koide_pair _ _).1, hc]
      positivity
    · rw [(koide_pair _ _).2, hc]
      apply mul_pos ha
      nlinarith [sq_nonneg (√2 * √(1/6) - 1)]
  · rw [ratio_two _ _ ha, hc, sq_sqrt (by norm_num)]
    norm_num

/-- 11.a · Próbki dla N = 3 i fazy zero są ściśle dodatnie.
Dwie z nich są równe, więc liczba próbek nie oznacza liczby różnych odczytów. -/
lemma three_zero_positive (a : ℝ) (ha : 0 < a) :
    ∀ k, 0 < uKoide 3 a 0 k := by
  have hc : cos (2 * π / 3) = -1/2 := by
    rw [show 2 * π / 3 = 2 * (π / 3) by ring, cos_two_mul, cos_pi_div_three]
    norm_num
  have hc' : cos (2 * π * 2 / 3) = -1/2 := by
    rw [show 2 * π * 2 / 3 = 2 * (2 * π / 3) by ring, cos_two_mul, hc]
    norm_num
  have h : 0 < 1 + √2 * (-1/2) := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_nonneg (√2 - 2)]
  intro k
  apply mul_pos ha
  fin_cases k
  · simp
    positivity
  · simpa only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat, mul_one, zero_add, hc] using h
  · simpa only [Fin.val_two, Nat.cast_ofNat, zero_add, hc'] using h

/-- 11.a · Konieczność dla dowolnej dopuszczalnej fazy. Przy jednej próbce
jej dodatniość pozwala skrócić iloraz do 1. -/
lemma fits_cardinality {N : ℕ} (hn : 0 < N) (a δ : ℝ) (ha : 0 < a)
    (h : fits N a δ) : N = 2 ∨ N = 3 := by
  obtain ⟨hp, hq⟩ := h
  rcases (show N = 1 ∨ N = 2 ∨ 2 < N by omega) with rfl | h₂ | h₃
  · rw [ratio, Fin.sum_univ_one, Fin.sum_univ_one, div_self (pow_ne_zero 2 (hp 0).ne')] at hq
    norm_num at hq
  · exact Or.inl h₂
  · rw [ratio_many h₃ a δ ha, div_eq_div_iff (by positivity) (by norm_num)] at hq
    have e : (N : ℝ) = 3 := by linarith
    exact Or.inr (by exact_mod_cast e)

/-- 11.a · no-go K11. Przy dodatniej skali i fazie zero dopuszczalność jest
równoważna N = 3 wyłącznie w zadanej rodzinie kosinusowej. -/
theorem zero_phase {N : ℕ} (hn : 0 < N) (a : ℝ) (ha : 0 < a) :
    fits N a 0 ↔ N = 3 := by
  constructor
  · intro h
    rcases fits_cardinality hn a 0 ha h with rfl | h₃
    · have hq := h.2
      rw [ratio_two a 0 ha, cos_zero] at hq
      norm_num at hq
    · exact h₃
  · rintro rfl
    refine ⟨three_zero_positive a ha, ?_⟩
    rw [ratio_many (by decide) a 0 ha, Nat.cast_ofNat]

/-- 11.a · no-go K11. Dopuszczenie wyboru fazy dodaje N = 2.
Sama relacja nie wybiera liczby pokoleń. -/
theorem free_phase {N : ℕ} (hn : 0 < N) (a : ℝ) (ha : 0 < a) :
    (∃ δ, fits N a δ) ↔ N = 2 ∨ N = 3 := by
  constructor
  · rintro ⟨δ, h⟩
    exact fits_cardinality hn a δ ha h
  · rintro (rfl | rfl)
    · exact ⟨_, two_phase_witness a ha⟩
    · exact ⟨0, (zero_phase (by decide) a ha).mpr rfl⟩

/-- 11.a · no-go K11. Istnienie fazy z dodatnimi próbkami wraz ze stałością
ilorazu 2/3 dla wszystkich faz charakteryzuje N = 3 w tej rodzinie.
Dodatniości nie wymagamy jednocześnie przy każdej fazie. -/
theorem robust_ratio {N : ℕ} (hn : 0 < N) (a : ℝ) (ha : 0 < a) :
    ((∃ δ, ∀ k, 0 < uKoide N a δ k) ∧ (∀ δ, ratio N a δ = 2/3)) ↔ N = 3 := by
  constructor
  · rintro ⟨⟨δ, hp⟩, hq⟩
    rcases fits_cardinality hn a δ ha ⟨hp, hq δ⟩ with rfl | h₃
    · have h := hq 0
      rw [ratio_two a 0 ha, cos_zero] at h
      norm_num at h
    · exact h₃
  · rintro rfl
    refine ⟨⟨0, three_zero_positive a ha⟩, fun δ => ?_⟩
    rw [ratio_many (by decide) a δ ha, Nat.cast_ofNat]

/-! ### 11.c · Dopełnienie dla parametru K i na granicy K = 1/2 -/

/-- 11.c · Równoważne równanie kwadratowe. Przy K < 1 mnożenie przez
1−K jest odwracalne. Nie ma tu dzielenia przez sumę pierwiastków. -/
lemma completion_square_iff (K S V x : ℝ) (hK : K < 1) :
    x ^ 2 + V = K * (x + S) ^ 2 ↔
      ((1 - K) * x - K * S) ^ 2 = K * S ^ 2 - (1 - K) * V := by
  constructor
  · intro h
    linear_combination (1 - K) * h
  · intro h
    apply mul_left_cancel₀ (sub_pos.mpr hK).ne'
    linear_combination h

/-- 11.c · no-go K11. Dla dowolnego zadanego K z otwartego przedziału
(1/2, 1) większy pierwiastek przekracza S i dopełnia relację.
Dane wejściowe muszą spełniać tylko S > 0 i V ≤ S². -/
theorem append_scalar_K (K S V : ℝ) (hK : 1/2 < K) (hK' : K < 1)
    (hs : 0 < S) (hv : V ≤ S ^ 2) :
    let x := (K * S + √(K * S ^ 2 - (1 - K) * V)) / (1 - K)
    S < x ∧ (x ^ 2 + V) / (x + S) ^ 2 = K := by
  intro x
  have hd : 0 < 1 - K := sub_pos.mpr hK'
  have hk : 1 - K < K := by linarith
  have hr : 0 < K * S ^ 2 - (1 - K) * V := by
    apply sub_pos.mpr
    exact (mul_le_mul_of_nonneg_left hv hd.le).trans_lt
      (mul_lt_mul_of_pos_right hk (by positivity))
  have hx : S < x := by
    unfold x
    rw [lt_div_iff₀ hd, mul_comm S]
    exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_right hk hs) (sqrt_nonneg _)
  have he : (1 - K) * x = K * S + √(K * S ^ 2 - (1 - K) * V) := by
    unfold x
    field_simp
  have hx₀ := hs.trans hx
  refine ⟨hx, ?_⟩
  rw [div_eq_iff (by positivity), completion_square_iff K S V x hK',
    he, add_sub_cancel_left, sq_sqrt hr.le]

/-- 11.c · Na granicy K = 1/2 dokładne uzupełnienie kwadratu
wymaga czynnika 2 po prawej stronie. -/
lemma half_square_iff (S V x : ℝ) (hne : x + S ≠ 0) :
    (x ^ 2 + V) / (x + S) ^ 2 = 1/2 ↔ (x - S) ^ 2 = 2 * (S ^ 2 - V) := by
  rw [div_eq_iff (pow_ne_zero 2 hne)]
  constructor
  · intro h
    linear_combination 2 * h
  · intro h
    linear_combination (1/2) * h

/-- 11.c · no-go K11. Na granicy K = 1/2 większy pierwiastek jest co najmniej
równy S. Z równania (x−S)² = 2(S²−V) wynika czynnik 2 pod pierwiastkiem.
Równość x = S zachodzi dokładnie dla V = S². -/
theorem append_half (S V : ℝ) (hs : 0 < S) (hv : V ≤ S ^ 2) :
    let x := S + √(2 * (S ^ 2 - V))
    S ≤ x ∧ (x ^ 2 + V) / (x + S) ^ 2 = 1/2 ∧ (x = S ↔ V = S ^ 2) := by
  intro x
  have hd := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hv)
  have hx : S ≤ x := le_add_of_nonneg_right (sqrt_nonneg _)
  have hx₀ := hs.trans_le hx
  refine ⟨hx, (half_square_iff S V x (by positivity)).mpr ?_, ?_⟩
  · unfold x
    rw [add_sub_cancel_left, sq_sqrt hd]
  · unfold x
    rw [add_eq_left, sqrt_eq_zero hd, mul_eq_zero, sub_eq_zero, eq_comm (a := S ^ 2)]
    norm_num

/-- 11.c · no-go K11. Dla jednego dodatniego składnika przy K = 1/2
jedynym dopełnieniem jest jego kopia. Nie można zachować ścisłego wzrostu. -/
theorem half_singleton (S x : ℝ) (hs : 0 < S) :
    (x ^ 2 + S ^ 2) / (x + S) ^ 2 = 1/2 ↔ x = S := by
  constructor
  · intro h
    have hn : x + S ≠ 0 := by
      intro hz
      rw [hz] at h
      norm_num at h
    have he := (half_square_iff S (S ^ 2) x hn).mp h
    rw [sub_self, mul_zero, sq_eq_zero_iff, sub_eq_zero] at he
    exact he
  · rintro rfl
    rw [div_eq_iff (by positivity)]
    ring

/-- 11.c · no-go K11. Jeżeli V < S², pominięcie czynnika dwa pod
pierwiastkiem w formule granicznej nie daje ilorazu 1/2. -/
theorem half_missing_factor (S V : ℝ) (hs : 0 < S) (hv : V < S^2) :
    let x := S + √(S^2 - V)
    (x^2 + V) / (x + S)^2 ≠ 1/2 := by
  intro x h
  have he := (half_square_iff S V x (by unfold x; positivity)).mp h
  unfold x at he
  rw [add_sub_cancel_left, sq_sqrt (sub_nonneg.mpr hv.le)] at he
  linarith

/-! ### 11.c · Gałąź dla K = 2/3 -/

/-- 11.c · Równanie ilorazu po uzupełnieniu kwadratu.
Warunek na mianownik chroni równoważność przy dzieleniu w ℝ. -/
lemma append_square_iff (S V x : ℝ) (hne : x + S ≠ 0) :
    (x ^ 2 + V) / (x + S) ^ 2 = 2/3 ↔ (x - 2 * S) ^ 2 = 6 * S ^ 2 - 3 * V := by
  rw [div_eq_iff (pow_ne_zero 2 hne)]
  constructor
  · intro h
    linear_combination 3 * h
  · intro h
    linear_combination (1/3) * h

/-- 11.c · no-go K11. Jawne dopełnienie dla Q = 2/3 przy S > 0 działa
w całym zakresie 3V ≤ 6S², również przy zerowym wyróżniku.
Jest to rozwiązanie algebraiczne, bez wyprowadzenia fizycznej masy τ. -/
theorem append_scalar (S V : ℝ) (hs : 0 < S) (hv : 3 * V ≤ 6 * S ^ 2) :
    let x := 2 * S + √(6 * S ^ 2 - 3 * V)
    S < x ∧ (x ^ 2 + V) / (x + S) ^ 2 = 2/3 := by
  intro x
  have hx : S < x := by
    unfold x
    linarith [sqrt_nonneg (6 * S ^ 2 - 3 * V)]
  have hx₀ := hs.trans hx
  refine ⟨hx, (append_square_iff S V x (by positivity)).mpr ?_⟩
  unfold x
  rw [add_sub_cancel_left, sq_sqrt (sub_nonneg.mpr hv)]

/-- 11.c · no-go K11. Każde rozwiązanie wymusza nieujemny wyróżnik i leży
poniżej jawnej gałęzi z plusem lub na niej, nawet dla V > S². -/
theorem append_scalar_maximal (S V x : ℝ) (h : (x ^ 2 + V) / (x + S) ^ 2 = 2/3) :
    3 * V ≤ 6 * S ^ 2 ∧ x ≤ 2 * S + √(6 * S ^ 2 - 3 * V) := by
  have hn : x + S ≠ 0 := by
    intro hz
    rw [hz] at h
    norm_num at h
  have he := (append_square_iff S V x hn).mp h
  constructor
  · linarith [sq_nonneg (x - 2 * S)]
  · rw [← he, sqrt_sq_eq_abs]
    linarith [le_abs_self (x - 2 * S)]

/-- 11.c · no-go K11. Dla momentów dodatniej listy (V ≤ S²) żądanie x > S
wybiera dokładnie większą gałąź. Sama nierówność 3V ≤ 6S² nie daje tego wyboru. -/
theorem append_scalar_upper_iff (S V x : ℝ) (hs : 0 < S) (hv : V ≤ S ^ 2)
    (hx : S < x) :
    (x ^ 2 + V) / (x + S) ^ 2 = 2/3 ↔ x = 2 * S + √(6 * S ^ 2 - 3 * V) := by
  constructor
  · intro h
    have hx₀ := hs.trans hx
    have he := (append_square_iff S V x (by positivity)).mp h
    have hp : 0 ≤ x - 2 * S := by
      by_contra! hneg
      have hh : 0 < (x - S) * (3 * S - x) := mul_pos (by linarith) (by linarith)
      nlinarith only [hh, he, hv, sq_nonneg S]
    rw [← he, sqrt_sq hp]
    ring
  · rintro rfl
    exact (append_scalar S V hs (by linarith [sq_nonneg S])).2

/-- 11.c · no-go K11. Postać egzystencjalna dla momentów dowolnej
niepustej rodziny dodatnich pierwiastków. -/
theorem append_scalar_exists (S V : ℝ) (hs : 0 < S) (hv : V ≤ S ^ 2) :
    ∃ x : ℝ, S < x ∧ (x ^ 2 + V) / (x + S) ^ 2 = 2/3 :=
  ⟨_, append_scalar S V hs (by linarith [sq_nonneg S])⟩

/-! ### 11.a · Swoboda dopełnienia poza rodziną kosinusową -/

/-- 11.a · Nowy składnik ma indeks none, a stare składniki zachowują indeksy
przez osadzenie some. Nie zmieniamy ani nie usuwamy powtórzeń. -/
def extend {ι : Type*} (a : ι → ℝ) (x : ℝ) : Option ι → ℝ
  | none => x
  | some i => a i

/-- 11.a · no-go K11. Każdą niepustą skończoną rodzinę dodatnich pierwiastków
można dopełnić do dowolnego K z (1/2, 1). Nowy składnik przekracza ich sumę
i każdy z osobna. W szczególności zachowujemy różnowartościowość. -/
theorem extend_any_K {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ℝ) (hK : 1/2 < K) (hK' : K < 1) (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ x, (∑ i, a i) < x ∧ (∀ i, a i < x) ∧ (∀ j, 0 < extend a x j) ∧
      (∑ j, (extend a x j) ^ 2) / (∑ j, extend a x j) ^ 2 = K ∧
      (Function.Injective a → Function.Injective (extend a x)) := by
  let S := ∑ i, a i
  let V := ∑ i, (a i) ^ 2
  let x := (K * S + √(K * S ^ 2 - (1 - K) * V)) / (1 - K)
  have hs : 0 < S := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hv : V ≤ S ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => (ha i).le)
  obtain ⟨hx, hq⟩ := append_scalar_K K S V hK hK' hs hv
  have hlt (i : ι) : a i < x :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i)) hx
  refine ⟨x, hx, hlt, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact hs.trans hx
    · exact ha i
  · rw [Fintype.sum_option, Fintype.sum_option]
    exact hq
  · intro hinj i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact ((hlt j).ne' he).elim
    | some i =>
      cases j with
      | none => exact ((hlt i).ne he).elim
      | some j => exact congrArg Option.some (hinj he)

/-- 11.a · no-go K11. Poza rodziną kosinusową dowolny niepusty skończony
układ dodatnich pierwiastków można rozszerzyć do Q = 2/3. Nowy pierwiastek
jest większy od wszystkich dotychczasowych. Sama relacja nie ustala liczności. -/
theorem extend_any {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ x, (∀ i, a i < x) ∧ (∀ j, 0 < extend a x j) ∧
      (∑ j, (extend a x j) ^ 2) / (∑ j, extend a x j) ^ 2 = 2/3 ∧
      (Function.Injective a → Function.Injective (extend a x)) := by
  obtain ⟨x, _, h⟩ := extend_any_K (2/3) (by norm_num) (by norm_num) a ha
  exact ⟨x, h⟩

/-! ### 11.b–c · Ilorazy kwadratów pierwiastków -/

/-- 11.b · no-go K11. Każde zadane r > 1 można zrealizować jako stosunek
drugiej masy do pierwszej przy dowolnym K z (1/2, 1). Pierwiastki 1, √r, v
są ściśle uporządkowane, a v przekracza sumę dwóch pierwszych. -/
theorem any_ratio_K (K r : ℝ) (hK : 1/2 < K) (hK' : K < 1) (hr : 1 < r) :
    ∃ u v : ℝ, 1 < u ∧ 1 + u < v ∧ u ^ 2 / 1 ^ 2 = r ∧
      (1 ^ 2 + u ^ 2 + v ^ 2) / (1 + u + v) ^ 2 = K := by
  let u := √r
  have hu₂ : u ^ 2 = r := sq_sqrt (by linarith)
  have hu : 1 < u := by nlinarith [show 0 ≤ u from sqrt_nonneg r]
  have hs : 0 < 1 + u := by linarith
  have hv : 1 ^ 2 + u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
  obtain ⟨hx, hq⟩ := append_scalar_K K (1 + u) (1 ^ 2 + u ^ 2) hK hK' hs hv
  refine ⟨u, _, hu, hx, by rw [one_pow, div_one, hu₂], ?_⟩
  rw [add_comm (1 ^ 2 + u ^ 2), add_comm (1 + u)]
  exact hq

/-- 11.b · no-go K11. Dowolny zewnętrzny stosunek r > 1 występuje
w dodatniej trójce o Q = 2/3. Sama relacja nie przewiduje μ/e. -/
theorem any_ratio (r : ℝ) (hr : 1 < r) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ u ^ 2 / 1 ^ 2 = r ∧
      (1 ^ 2 + u ^ 2 + v ^ 2) / (1 + u + v) ^ 2 = 2/3 := by
  obtain ⟨u, v, hu, hv, h⟩ := any_ratio_K (2/3) r (by norm_num) (by norm_num) hr
  exact ⟨u, v, by linarith, by linarith, h⟩

/-- 11.c · no-go K11. Po wyborze większej gałęzi stosunek trzeciej masy do
pierwszej jest kwadratem ilorazu pierwiastków. Zależy od wciąż swobodnego
ilorazu u/p. Nie wynika stąd liczbowa wartość τ/e. -/
theorem upper_mass_ratio (p u x : ℝ) (hp : 0 < p) (hu : 0 < u) (hx : p + u < x)
    (hq : (p ^ 2 + u ^ 2 + x ^ 2) / (p + u + x) ^ 2 = 2/3) :
    (x / p) ^ 2 =
      (2 * (1 + u / p) + √(6 * (1 + u / p) ^ 2 - 3 * (1 + (u / p) ^ 2))) ^ 2 := by
  have hx₀ : 0 < x := by linarith
  have ht := div_pos hu hp
  have hs : 1 + u / p < x / p := by
    rw [lt_div_iff₀ hp, add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    exact hx
  have hv : 1 + (u / p) ^ 2 ≤ (1 + u / p) ^ 2 := by nlinarith
  apply congrArg (fun y : ℝ => y ^ 2)
  apply (append_scalar_upper_iff _ _ _ (by positivity) hv hs).mp
  rw [div_eq_iff (by positivity)] at hq ⊢
  field_simp
  linear_combination 3 * hq

/-- 11.c · no-go K11. Nawet przy wyborze większej gałęzi i normalizacji
pierwszego pierwiastka do 1 stosunek trzeciej masy do pierwszej nie ma
wspólnego ograniczenia z góry na dodatnich trójkach o Q = 2/3. -/
theorem upper_mass_ratio_unbounded (B : ℝ) :
    ∃ u v : ℝ, 1 < u ∧ 1 + u < v ∧
      (1 ^ 2 + u ^ 2 + v ^ 2) / (1 + u + v) ^ 2 = 2/3 ∧ B < (v / 1) ^ 2 := by
  let r := max B 1 + 1
  have hr : 1 < r := by unfold r; linarith [le_max_right B 1]
  have hB : B < r := by unfold r; linarith [le_max_left B 1]
  obtain ⟨u, v, hu, hv, he, hq⟩ := any_ratio_K (2/3) r (by norm_num) (by norm_num) hr
  rw [one_pow, div_one] at he
  refine ⟨u, v, hu, hv, hq, ?_⟩
  rw [div_one]
  have hp : 0 < (v - u) * (v + u) := mul_pos (by linarith) (by linarith)
  nlinarith only [hp, he, hB]

/-! ## Kontrola aksjomatów -/

#print axioms int_eq_of_abs_sub_lt_one
#print axioms lattice_charge_eq_of_gap_lt_one
#print axioms out
#print axioms out_eq_im
#print axioms out_reverse
#print axioms Rule
#print axioms basis
#print axioms basis_step
#print axioms basis_unit
#print axioms rule_iff_frame
#print axioms pairInner_su2Step
#print axioms rule_of_isometry
#print axioms rule_of_gram
#print axioms rule_frame
#print axioms exchange_phase
#print axioms rule_relative_real
#print axioms two_site_obstruction
#print axioms dir
#print axioms dir_unit_iff
#print axioms dir_star
#print axioms direct_rule
#print axioms via
#print axioms via_norm_ne_zero_iff
#print axioms via_product
#print axioms via_phase
#print axioms triangle_phase_invariant
#print axioms triangle_determined_by_blochHiggs
#print axioms normalized_via_product
#print axioms triangle_argument
#print axioms three_site_current_phase_invariant
#print axioms three_site_current
#print axioms three_site_reverse
#print axioms blochProj_triangle_trace
#print axioms triangle_experiment
#print axioms uKoide
#print axioms ratio
#print axioms fits
#print axioms cos_grid_sum
#print axioms koide_moments
#print axioms ratio_many
#print axioms koide_pair
#print axioms ratio_two
#print axioms two_phase_witness
#print axioms three_zero_positive
#print axioms fits_cardinality
#print axioms zero_phase
#print axioms free_phase
#print axioms robust_ratio
#print axioms completion_square_iff
#print axioms append_scalar_K
#print axioms half_square_iff
#print axioms append_half
#print axioms half_singleton
#print axioms half_missing_factor
#print axioms append_square_iff
#print axioms append_scalar
#print axioms append_scalar_maximal
#print axioms append_scalar_upper_iff
#print axioms append_scalar_exists
#print axioms extend
#print axioms extend_any_K
#print axioms extend_any
#print axioms any_ratio_K
#print axioms any_ratio
#print axioms upper_mass_ratio
#print axioms upper_mass_ratio_unbounded

end SeedCore.L5_BargmannTriangleAndKoideNoGo
