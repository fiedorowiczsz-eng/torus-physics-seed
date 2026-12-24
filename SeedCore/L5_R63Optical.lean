import SeedCore.L3_R63Hodge
import SeedCore.L5_DiscreteOpticalInvariants

/-!
# R63 i optyka Maxwella–Plebańskiego na torusie (L5)

Wierzchołkami pełnego grafu są łącza. Graf powstaje
przez obliczenie macierzy operatora na pojedynczych łączach. Suma wiersza
znika dla każdego `np`. Przy symetrii `np` graf ma symetryczne
wagi, a dla nieujemnych symetrycznych `np` również nieujemną formę, mimo
możliwych ujemnych wag poszczególnych par.
Wielkość `ne` jest osobnym współczynnikiem na łączach. Przy braku symetrii
`np` energia wymaga uśrednienia odwrotności po zamianie osi. Zachowanie
zmodyfikowanej energii w iteracji Yee nie gwarantuje stabilności kroku.

Główne wyniki to `LcW_opticalWeights`, `optical_pairs_quadratic`,
`opticalEnergy_state`, `shadowEnergy_state`, `positive_medium_nonneg_iff`,
`axial_positive_reduction`, `axial_polarization_iff` oraz `axial_yee_iter`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_R63Optical

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L3_BondTransferAndWeightedLaplacian
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants
open SeedCore.L3_R63Hodge

/-! ## Graf łączy i macierz operatora -/

section Coordinates
variable {n : Fin 3 → ℕ}

/-- Wierzchołek grafu optycznego oznacza dodatnie łącze o zadanym początku i osi. -/
abbrev LinkVertex (n : Fin 3 → ℕ) := Fin 3 × Sites n

/-- Przejście z tablicy łączy do funkcji na wierzchołkach. -/
def onLinks (A : LinkArray n) (i : LinkVertex n) : ℝ := A i.1 i.2

/-- Współrzędne grafu nie pomijają żadnego wektora testowego. -/
theorem onLinks_surjective : Function.Surjective (onLinks (n := n)) := by
  intro f
  exact ⟨fun a x => f (a, x), rfl⟩

/-- Pole równe jeden na pojedynczym łączu i zero na pozostałych. -/
def unitLink (j : LinkVertex n) : LinkArray n :=
  fun a x => if (a, x) = j then 1 else 0

/-- Iloczyn na wierzchołkach zgadza się z iloczynem łączy Hodge'a. -/
theorem onLinks_dot (F G : LinkArray n) :
    (∑ i, onLinks F i * onLinks G i) = dotLinks F G := by
  rw [Fintype.sum_prod_type]
  rfl

/-- Impuls wybiera współrzędną pola. -/
theorem unitLink_dot (i : LinkVertex n) (A : LinkArray n) :
    dotLinks (unitLink i) A = onLinks A i := by
  rw [← onLinks_dot]
  simp [onLinks, unitLink, ite_mul]

end Coordinates

section Operator
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Współczynnik macierzy przestrzennej przed podzieleniem przez masę `ne`. -/
def opticalEntry (np : PlaqWeight n) (i j : LinkVertex n) : ℝ :=
  onLinks (opticalCurlB np (unitLink j)) i

/-- Wagi grafu R63. Przekątną zerujemy, gdyż nie wnosi wkładu do różnic. -/
def opticalWeights (np : PlaqWeight n) (i j : LinkVertex n) : ℝ :=
  if i = j then 0 else -opticalEntry np i j

/-- Rozwinięcie strumienia przez cztery współczynniki brzegu plakietki.
Przy krótkich okresach pokrywające się składniki kasują się algebraicznie. -/
theorem flux_unitLink_sum (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    (∑ j, flux (unitLink j) a b x * onLinks A j) = flux A a b x := by
  simp only [flux, unitLink, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq]
  rfl

/-- Rzeczywista macierz działa przez sumowanie odpowiedzi na impulsy.
To wyprowadzenie nie zakłada symetrii ani dodatniości ośrodka. -/
theorem opticalEntry_apply (np : PlaqWeight n) (A : LinkArray n) (i : LinkVertex n) :
    (∑ j, opticalEntry np i j * onLinks A j) = onLinks (opticalCurlB np A) i := by
  change (∑ j, opticalCurlB np (unitLink j) i.1 i.2 * onLinks A j) =
    opticalCurlB np A i.1 i.2
  unfold opticalCurlB
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [sub_mul, div_mul_eq_mul_div, Finset.sum_sub_distrib, ← Finset.sum_div,
    flux_unitLink_sum]

/-- Suma każdego wiersza znika, bo pole stałe ma zerowy strumień. -/
theorem opticalEntry_row_zero (np : PlaqWeight n) (i : LinkVertex n) :
    (∑ j, opticalEntry np i j) = 0 := by
  simpa [onLinks, opticalCurlB, flux] using opticalEntry_apply np (fun _ _ => 1) i

/-- Pełna równość operatorów R63 i `opticalCurlB` dla dowolnych zmiennych wag.
Nie narzucamy warunku poprzeczności na pole. -/
theorem LcW_opticalWeights (np : PlaqWeight n) (A : LinkArray n) :
    LcW (opticalWeights np) (onLinks A) = onLinks (opticalCurlB np A) := by
  funext i
  have term (j : LinkVertex n) :
      opticalWeights np i j * (onLinks A i - onLinks A j) =
      opticalEntry np i j * onLinks A j - opticalEntry np i j * onLinks A i := by
    by_cases h : i = j
    · subst j
      simp
    · rw [opticalWeights, ite_eq_right h]
      ring
  unfold LcW
  simp only [term, Finset.sum_sub_distrib, ← Finset.sum_mul, opticalEntry_row_zero,
    zero_mul, sub_zero, opticalEntry_apply]

/-- Postać macierzy przez współczynniki incydencji `flux (unitLink i)`.
Czynnik 1/2 pochodzi z obu orientacji plakietki. -/
theorem opticalEntry_incidence (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (i j : LinkVertex n) :
    opticalEntry np i j = (1 / 2 : ℝ) *
      ∑ a, ∑ b, ∑ x, flux (unitLink j) a b x * flux (unitLink i) a b x / np a b x := by
  rw [optical_ibp np hs]
  exact (unitLink_dot i (opticalCurlB np (unitLink j))).symm

/-- Symetria plakietek przenosi się na graf, także przy zmiennym `np`. -/
theorem opticalWeights_symmetric (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (i j : LinkVertex n) :
    opticalWeights np i j = opticalWeights np j i := by
  by_cases h : i = j
  · subst j
    rfl
  · rw [opticalWeights, opticalWeights, ite_eq_right h, ite_eq_right (Ne.symm h),
      opticalEntry_incidence np hs, opticalEntry_incidence np hs]
    simp only [mul_comm]

/-- Niesymetryczny operator też ma dokładną postać grafową w iloczynie łączy. -/
theorem graphForm_optical (np : PlaqWeight n) (F A : LinkArray n) :
    graphForm (opticalWeights np) (onLinks F) (onLinks A) = dotLinks F (opticalCurlB np A) := by
  rw [graphForm, LcW_opticalWeights, onLinks_dot]

/-- Całkowanie przez części z L5 wprost dla formy R63. -/
theorem graphForm_optical_ibp (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (F A : LinkArray n) :
    graphForm (opticalWeights np) (onLinks F) (onLinks A) =
      (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ x, flux A a b x * flux F a b x / np a b x := by
  rw [graphForm_optical, optical_ibp np hs]
  rfl

/-- Pełna suma po uporządkowanych parach łączy to suma po zorientowanych
plakietkach, z wszystkimi wyrazami mieszanymi. -/
theorem optical_pairs_bilinear (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (F A : LinkArray n) :
    (∑ i, ∑ j, opticalWeights np i j * (onLinks F i - onLinks F j) *
      (onLinks A i - onLinks A j)) =
      ∑ a, ∑ b, ∑ x, flux A a b x * flux F a b x / np a b x := by
  rw [← weighted_green _ (opticalWeights_symmetric np hs)]
  change 2 * graphForm (opticalWeights np) (onLinks F) (onLinks A) = _
  rw [graphForm_optical_ibp np hs]
  ring

/-- Jawna postać kwadratowa na grafie łączy dla dowolnego pola wektorowego. -/
theorem optical_pairs_quadratic (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (A : LinkArray n) :
    (∑ i, ∑ j, opticalWeights np i j * (onLinks A i - onLinks A j) ^ 2) =
      ∑ a, ∑ b, ∑ x, flux A a b x ^ 2 / np a b x := by
  simpa only [sq, mul_assoc] using optical_pairs_bilinear np hs A A

/-- Nieujemność pełnej formy wynika z kwadratów strumienia. Nie wymaga
nieujemności poszczególnych wag grafu łączy. -/
theorem optical_graph_psd {np : PlaqWeight n} (hs : ∀ a b x, np a b x = np b a x)
    (hnp : ∀ a b x, 0 ≤ np a b x) (f : LinkVertex n → ℝ) :
    0 ≤ graphForm (opticalWeights np) f f := by
  obtain ⟨A, rfl⟩ := onLinks_surjective f
  rw [graphForm_optical_ibp np hs]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun x _ => div_nonneg (mul_self_nonneg _) (hnp a b x))

end Operator

/-! ## Wagi narożników i warunek symetrii -/

section Corners
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- W kierunku o okresie większym od jednego dodatnie przesunięcie zmienia
daną współrzędną. -/
theorem after_coord_ne {a : Fin 3} (ha : 1 < n a) (x : Sites n) :
    after a x a ≠ x a := by
  intro h
  rw [after, Function.update_self] at h
  have he : (1 : Fin (n a)) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  have he' := congrArg Fin.val he
  rw [Fin.val_one', Nat.mod_eq_of_lt ha] at he'
  exact one_ne_zero he'

/-- Dla osi jednoelementowej przesunięcie dodatnie niczego nie zmienia. -/
theorem after_eq_of_short {a : Fin 3} (ha : ¬ 1 < n a) (x : Sites n) :
    after a x = x := by
  have hall (y : Fin (n a)) : y.val = 0 := by omega
  have hc : x a + 1 = x a := Fin.ext ((hall _).trans (hall _).symm)
  rw [after, hc, Function.update_eq_self]

/-- Dla osi jednoelementowej przesunięcie wsteczne także jest identycznością. -/
theorem before_eq_of_short {a : Fin 3} (ha : ¬ 1 < n a) (x : Sites n) :
    before a x = x := by
  have h : before a (after a x) = x := (translation (n := n) a).symm_apply_apply x
  rwa [after_eq_of_short ha] at h

/-- Dwa kolejne dodatnie łącza na brzegu nieosobliwej plakietki mają
ten sam znak incydencji. Waga grafu jest zatem ujemna dla dodatniego `np`.
Obliczenie lokalne nie wymaga symetrii. -/
theorem opticalWeights_corner (np : PlaqWeight n) {a b : Fin 3}
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) (x : Sites n) :
    opticalWeights np (a, x) (b, after a x) = -(np a b x)⁻¹ := by
  have hax : x ≠ after a x := fun h => after_coord_ne ha x (congrFun h.symm a)
  have hbx : before b x ≠ x := by
    intro h
    have h' : after b (before b x) = x := (translation (n := n) b).apply_symm_apply x
    rw [h] at h'
    exact after_coord_ne hb x (congrFun h' b)
  have habx : before b x ≠ after a x := by
    intro h
    have hh := congrFun h.symm a
    rw [before, Function.update_of_ne hab] at hh
    exact after_coord_ne ha x hh
  have hshift : after a (before b x) ≠ after a x :=
    fun h => hbx ((translation (n := n) a).injective h)
  have hij : (a, x) ≠ (b, after a x) := fun h => hab (congrArg Prod.fst h)
  rw [opticalWeights, ite_eq_right hij]
  change -(opticalCurlB np (unitLink (b, after a x)) a x) = _
  unfold opticalCurlB
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp [flux, unitLink, hab, hax, habx, hshift]
  · intro c _ hc
    simp [flux, unitLink, hab, hc]

/-- Waga pary w odwrotnej orientacji odczytuje dokładnie transponowaną
wagę plakietki. To również obliczenie dla dowolnego ośrodka. -/
theorem opticalWeights_corner_reverse (np : PlaqWeight n) {a b : Fin 3}
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) (x : Sites n) :
    opticalWeights np (b, after a x) (a, x) = -(np b a x)⁻¹ := by
  have hax : after a x ≠ x := fun h => after_coord_ne ha x (congrFun h a)
  have hbx : after b x ≠ x := fun h => after_coord_ne hb x (congrFun h b)
  have hba : after b (after a x) ≠ x := by
    intro h
    have hh := congrFun h a
    change Function.update (after a x) b (after a x b + 1) a = _ at hh
    rw [Function.update_of_ne hab] at hh
    exact after_coord_ne ha x hh
  have hstep : before a (after a x) = x := (translation (n := n) a).symm_apply_apply x
  have hij : (b, after a x) ≠ (a, x) := fun h => hab (congrArg Prod.fst h.symm)
  rw [opticalWeights, ite_eq_right hij]
  change -(opticalCurlB np (unitLink (a, x)) b (after a x)) = _
  unfold opticalCurlB
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [hstep, flux, unitLink, Ne.symm hab, hax, hbx, hba, neg_div]
  · intro c _ hc
    simp [flux, unitLink, Ne.symm hab, hc]

/-- Już jedna czynna plakietka o dodatnich wagach wyklucza reprezentację
pełnej formy przez jakiekolwiek nieujemne wagi na łączach. Dopuszczamy
nawet grafy skierowane i wymagamy jedynie zgodności form kwadratowych. -/
theorem no_nonneg_optical_form (np : PlaqWeight n) {a b : Fin 3}
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) (x : Sites n)
    (hpos : 0 < (np a b x)⁻¹ + (np b a x)⁻¹) :
    ¬ ∃ c : LinkVertex n → LinkVertex n → ℝ, (∀ i j, 0 ≤ c i j) ∧
      ∀ A : LinkArray n, graphForm c (onLinks A) (onLinks A) =
        dotLinks A (opticalCurlB np A) := by
  rintro ⟨c, hc, h⟩
  have hq (f : LinkVertex n → ℝ) :
      graphForm c f f = graphForm (opticalWeights np) f f := by
    obtain ⟨A, rfl⟩ := onLinks_surjective f
    rw [h, graphForm_optical]
  have hij : (a, x) ≠ (b, after a x) := fun he => hab (congrArg Prod.fst he)
  have hh := pair_weight_of_quadratic hq hij
  rw [opticalWeights_corner np hab ha hb x, opticalWeights_corner_reverse np hab ha hb x] at hh
  linarith [hc (a, x) (b, after a x), hc (b, after a x) (a, x)]

end Corners

section Reciprocity
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Gdy wszystkie trzy okresy przekraczają jeden, symetria `np` jest także
konieczna dla dwuliniowej tożsamości całkowania przez części z L5. -/
theorem optical_ibp_iff_symmetric (np : PlaqWeight n) (hn : ∀ a, 1 < n a) :
    (∀ A F : LinkArray n, (1 / 2 : ℝ) *
      (∑ a, ∑ b, ∑ x, flux A a b x * flux F a b x / np a b x) =
        dotLinks F (opticalCurlB np A)) ↔ ∀ a b x, np a b x = np b a x := by
  constructor
  · intro h a b x
    by_cases hab : a = b
    · subst b
      rfl
    have hm (i j : LinkVertex n) : opticalEntry np i j = opticalEntry np j i := by
      rw [opticalEntry, opticalEntry, ← unitLink_dot i, ← unitLink_dot j,
        ← h (unitLink j) (unitLink i), ← h (unitLink i) (unitLink j)]
      simp only [mul_comm]
    have hw (i j : LinkVertex n) : opticalWeights np i j = opticalWeights np j i := by
      simp only [opticalWeights, hm i j, eq_comm (a := i) (b := j)]
    have hc := hw (a, x) (b, after a x)
    rw [opticalWeights_corner np hab (hn a) (hn b) x,
      opticalWeights_corner_reverse np hab (hn a) (hn b) x] at hc
    exact inv_injective (neg_injective hc)
  · intro hs A F
    exact optical_ibp np hs A F

end Reciprocity

section FluxWeights
variable {n : Fin 3 → ℕ}

/-- Współczynnik efektywny formy strumieni. Uśredniamy odwrotności,
bo na plakietkach L5 występuje dzielenie przez `np`. -/
def reciprocalAverage (np : PlaqWeight n) : PlaqWeight n :=
  fun a b x => (((np a b x)⁻¹ + (np b a x)⁻¹) / 2)⁻¹

/-- Symetryzacja jest jawna także dla mianowników zerowych w ciele Lean. -/
theorem reciprocalAverage_symmetric (np : PlaqWeight n) (a b : Fin 3) (x : Sites n) :
    reciprocalAverage np a b x = reciprocalAverage np b a x := by
  unfold reciprocalAverage
  rw [add_comm]

/-- Dla fizycznych symetrycznych tablic współczynnik pozostaje niezmieniony. -/
theorem reciprocalAverage_eq {np : PlaqWeight n} (hs : ∀ a b x, np a b x = np b a x) :
    reciprocalAverage np = np := by
  funext a b x
  rw [reciprocalAverage, hs b a x, add_self_div_two, inv_inv]

variable [∀ a, NeZero (n a)]

/-- Suma po obu orientacjach plakietki widzi tylko średnią odwrotności.
To tożsamość formy strumieni, bez zmieniania operatora ewolucji. -/
theorem flux_form_average (np : PlaqWeight n) (A F : LinkArray n) :
    (∑ a, ∑ b, ∑ x, flux A a b x * flux F a b x / reciprocalAverage np a b x) =
      ∑ a, ∑ b, ∑ x, flux A a b x * flux F a b x / np a b x := by
  let t (a b : Fin 3) (x : Sites n) := flux A a b x * flux F a b x / np a b x
  have hp (a b : Fin 3) (x : Sites n) :
      flux A a b x * flux F a b x / reciprocalAverage np a b x =
        (t a b x + t b a x) / 2 := by
    unfold t
    rw [flux_skew A b a x, flux_skew F b a x]
    simp only [reciprocalAverage, div_eq_mul_inv, inv_inv]
    ring
  have ht : (∑ a, ∑ b, ∑ x, t b a x) = ∑ a, ∑ b, ∑ x, t a b x := Finset.sum_comm
  simp only [hp, ← Finset.sum_div, Finset.sum_add_distrib, ht, add_self_div_two]
  rfl

/-- Dla dowolnej tablicy, także niesymetrycznej, otrzymujemy graf dla całej
formy `curl* W curl`. Przy symetrii ten sam graf realizuje operator L5. -/
theorem graphForm_flux_all (np : PlaqWeight n) (F A : LinkArray n) :
    graphForm (opticalWeights (reciprocalAverage np)) (onLinks F) (onLinks A) =
      (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ x, flux A a b x * flux F a b x / np a b x := by
  rw [graphForm_optical_ibp _ (reciprocalAverage_symmetric np), flux_form_average]

end FluxWeights

/-! ## Energia, rozkład Hodge’a i graf całego stanu -/

section Energies
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Prawo Gaussa dla pola podłużnego jest równaniem Poissona R63 z wagami `ne`. -/
theorem opticalGauss_electro (ne : LinkArray n) (p : ScalarField n) :
    opticalGauss ne (electro p) = LcW (siteWeights ne) p := by
  rw [LcW_siteWeights]
  rfl

/-- Jawna postać energii jako sumy składnika elektrycznego i formy R63. -/
theorem opticalEnergy_graph (ne : LinkArray n) (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (A E : LinkArray n) :
    opticalEnergy ne np A E = weightedLinkEnergy ne E +
      graphForm (opticalWeights np) (onLinks A) (onLinks A) / 2 := by
  rw [graphForm_optical_ibp np hs]
  simp only [opticalEnergy, weightedLinkEnergy, sq]
  ring

/-- Oba składniki energii są formami R63, gdy pole elektryczne jest podłużne.
Grafy mają wówczas różne zbiory wierzchołków. -/
theorem opticalEnergy_electro (ne : LinkArray n) (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (A : LinkArray n) (p : ScalarField n) :
    opticalEnergy ne np A (electro p) = graphForm (siteWeights ne) p p / 2 +
      graphForm (opticalWeights np) (onLinks A) (onLinks A) / 2 := by
  rw [opticalEnergy_graph ne np hs, weightedLinkEnergy_electro]

/-- Grafowa wersja dokładnego niezmiennika kroku Stranga–Yee. -/
def graphShadow (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n) : ℝ :=
  weightedLinkEnergy ne E + graphForm (opticalWeights np) (onLinks A) (onLinks A) / 2 -
    (dt ^ 2 / 8) * graphForm (opticalWeights np) (onLinks E) (onLinks E)

/-- Energia zmodyfikowana z L5 ma dokładnie współczynnik `dt²/8` przy formie R63. -/
theorem shadowEnergy_graph (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (A E : LinkArray n) :
    shadowEnergy dt ne np A E = graphShadow dt ne np A E := by
  rw [shadowEnergy_eq_opticalEnergy_sub_curl dt ne np hs, opticalEnergy_graph ne np hs,
    graphShadow, graphForm_optical np E E]
  rfl

/-- Niezmiennik grafowy po dowolnej liczbie kroków, bez ograniczenia na `dt`. -/
theorem graphShadow_iter (dt : ℝ) {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hs : ∀ a b x, np a b x = np b a x)
    (s : LinkArray n × LinkArray n) (k : ℕ) :
    graphShadow dt ne np ((opticalYeeStep dt ne np)^[k] s).1
      ((opticalYeeStep dt ne np)^[k] s).2 = graphShadow dt ne np s.1 s.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← shadowEnergy_graph dt ne np hs,
      opticalYeeStep_shadowEnergy_exact dt hne hs, shadowEnergy_graph dt ne np hs, ih]

/-- Dodanie lub odjęcie pola podłużnego nie zmienia strumienia żadnej plakietki. -/
theorem flux_sub_electro (A : LinkArray n) (p : ScalarField n) :
    flux (A - electro p) = flux A := by
  funext a b x
  simp only [flux, Pi.sub_apply, electro]
  rw [after_comm a b]
  ring

/-- Jedyny potencjał o sumie zerowej oddziela część podłużną. Zarówno energia
fizyczna, jak i zmodyfikowana tracą dokładnie tę samą energię R63.
Rozkład nie wymaga symetrii `np`, bo strumień pola podłużnego znika punktowo. -/
theorem optical_hodge_split (dt : ℝ) {ne : LinkArray n} (hne : ∀ a x, 0 < ne a x)
    (np : PlaqWeight n) (A E : LinkArray n) :
    ∃! p : ScalarField n, (∑ x, p x) = 0 ∧ LcW (siteWeights ne) p = opticalGauss ne E ∧
      opticalGauss ne (E - electro p) = 0 ∧
      opticalEnergy ne np A E = graphForm (siteWeights ne) p p / 2 +
        opticalEnergy ne np A (E - electro p) ∧
      shadowEnergy dt ne np A E = graphForm (siteWeights ne) p p / 2 +
        shadowEnergy dt ne np A (E - electro p) := by
  obtain ⟨p, ⟨h0, hp⟩, hu⟩ :=
    (weighted_poisson_iff hne _).mpr (divergence_sum (ne * E))
  obtain ⟨hg, _, he⟩ := weighted_energy_split ne E p hp
  have ho : opticalEnergy ne np A E = graphForm (siteWeights ne) p p / 2 +
      opticalEnergy ne np A (E - electro p) := by
    unfold opticalEnergy
    unfold weightedLinkEnergy at he
    rw [he, add_assoc]
  refine ⟨p, ⟨h0, hp, hg, ho, ?_⟩, fun q hq => hu q ⟨hq.1, hq.2.1⟩⟩
  unfold shadowEnergy
  rw [ho, flux_sub_electro, add_sub_assoc]

end Energies

section State

/-- Dwie kopie łączy, dla `A` i dla `E`, oraz wspólny wierzchołek odniesienia
dla pola elektrycznego. -/
abbrev StateVertex (n : Fin 3 → ℕ) := LinkVertex n ⊕ Option (LinkVertex n)

variable {n : Fin 3 → ℕ}

/-- Włożenie stanu fizycznego z przypiętą wartością zero w punkcie odniesienia. -/
def stateValues (A E : LinkArray n) : StateVertex n → ℝ
  | .inl i => onLinks A i
  | .inr (some i) => onLinks E i
  | .inr none => 0

variable [∀ a, NeZero (n a)]

/-- Jeden graf dla energii całego stanu. Parametr `τ = 0` daje energię fizyczną,
a `τ = dt²/4` zmodyfikowaną. Wagi gwiazdy elektrycznej są dokładnie równe `ne`. -/
def stateWeights (τ : ℝ) (ne : LinkArray n) (np : PlaqWeight n) :
    StateVertex n → StateVertex n → ℝ
  | .inl i, .inl j => opticalWeights (reciprocalAverage np) i j
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr (some i), .inr (some j) => -τ * opticalWeights (reciprocalAverage np) i j
  | .inr (some i), .inr none => onLinks ne i
  | .inr none, .inr (some i) => onLinks ne i
  | .inr none, .inr none => 0

/-- Graf obu energii jest symetryczny, bo suma strumieni uśrednia orientacje. -/
theorem stateWeights_symmetric (τ : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (u v : StateVertex n) : stateWeights τ ne np u v = stateWeights τ ne np v u := by
  have hs := opticalWeights_symmetric _ (reciprocalAverage_symmetric np)
  rcases u with i | (_ | i) <;> rcases v with j | (_ | j) <;> simp only [stateWeights, hs]

/-- Wiersz części magnetycznej nie zależy od pola elektrycznego. -/
theorem LcW_state_A (τ : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n)
    (i : LinkVertex n) :
    LcW (stateWeights τ ne np) (stateValues A E) (.inl i) =
      LcW (opticalWeights (reciprocalAverage np)) (onLinks A) i := by
  rw [LcW, Fintype.sum_sum_type]
  simp [stateWeights, stateValues, LcW]

/-- Wiersz części elektrycznej składa się z masy i poprawki magnetycznej. -/
theorem LcW_state_E (τ : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n)
    (i : LinkVertex n) :
    LcW (stateWeights τ ne np) (stateValues A E) (.inr (some i)) =
      onLinks ne i * onLinks E i -
        τ * LcW (opticalWeights (reciprocalAverage np)) (onLinks E) i := by
  rw [LcW, Fintype.sum_sum_type, Fintype.sum_option]
  simp [stateWeights, stateValues, LcW, Finset.mul_sum, mul_assoc, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- Jedna forma R63 ujmuje oba składniki energii dowolnego stanu,
nawet jeśli pole elektryczne nie jest podłużne. -/
theorem graphForm_state (τ : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n) :
    graphForm (stateWeights τ ne np) (stateValues A E) (stateValues A E) =
      graphForm (opticalWeights (reciprocalAverage np)) (onLinks A) (onLinks A) +
      dotLinks E (ne * E) -
      τ * graphForm (opticalWeights (reciprocalAverage np)) (onLinks E) (onLinks E) := by
  rw [graphForm, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [stateValues, LcW_state_A, LcW_state_E, zero_mul, zero_add]
  rw [← onLinks_dot, add_sub_assoc]
  congr 1
  simp only [graphForm, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    onLinks, Pi.mul_apply, mul_left_comm]

/-- Energia fizyczna to połowa jednej formy grafowej, bez warunku symetrii. -/
theorem opticalEnergy_state (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n) :
    opticalEnergy ne np A E =
      graphForm (stateWeights 0 ne np) (stateValues A E) (stateValues A E) / 2 := by
  rw [graphForm_state, graphForm_flux_all np A A, zero_mul, sub_zero]
  change weightedLinkEnergy ne E + _ = _
  rw [weightedLinkEnergy_dot]
  simp only [sq]
  ring

/-- Również energia zmodyfikowana jest połową formy jednego grafu.
Jej zachowanie w dynamice wymaga osobnych hipotez. -/
theorem shadowEnergy_state (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n) :
    shadowEnergy dt ne np A E =
      graphForm (stateWeights (dt ^ 2 / 4) ne np) (stateValues A E) (stateValues A E) / 2 := by
  rw [shadowEnergy, opticalEnergy_state, graphForm_state, graphForm_state,
    graphForm_flux_all np E E]
  simp only [sq]
  ring

end State

/-! ## Masa w równaniu ewolucji i niezmienniki -/

section Mass
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- W równaniu dla pochodnej `E` każdy wiersz wymaga jeszcze dzielenia przez
własne `ne`. W rezultacie graf może być skierowany. -/
def massWeights (ne : LinkArray n) (np : PlaqWeight n) (i j : LinkVertex n) : ℝ :=
  (onLinks ne i)⁻¹ * opticalWeights np i j

/-- Operator występujący w dynamice ciągłej i w kroku Yee. -/
theorem LcW_massWeights (ne : LinkArray n) (np : PlaqWeight n) (A : LinkArray n)
    (a : Fin 3) (x : Sites n) :
    LcW (massWeights ne np) (onLinks A) (a, x) = (ne a x)⁻¹ * opticalCurlB np A a x := by
  have scale (i : LinkVertex n) : LcW (massWeights ne np) (onLinks A) i =
      (onLinks ne i)⁻¹ * LcW (opticalWeights np) (onLinks A) i := by
    simp only [LcW, massWeights, Finset.mul_sum, mul_assoc]
  rw [scale, LcW_opticalWeights]
  rfl

/-- Równowaga szczegółowa względem mas `ne`, bez założenia ich stałości. -/
theorem massWeights_balance {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hs : ∀ a b x, np a b x = np b a x)
    (i j : LinkVertex n) :
    onLinks ne i * massWeights ne np i j = onLinks ne j * massWeights ne np j i := by
  unfold massWeights onLinks
  rw [mul_inv_cancel_left₀ (hne _ _), mul_inv_cancel_left₀ (hne _ _),
    opticalWeights_symmetric np hs]

/-- Przy ważeniu pierwszego argumentu przez `ne` znika czynnik masowy z ewolucji.
Tym samym dostajemy właściwą formę nawet dla przestrzennie zmiennego `ne`. -/
theorem graphForm_mass_balance {ne : LinkArray n} (hne : ∀ a x, ne a x ≠ 0)
    (np : PlaqWeight n) (F A : LinkArray n) :
    graphForm (massWeights ne np) (onLinks (ne * F)) (onLinks A) =
      graphForm (opticalWeights np) (onLinks F) (onLinks A) := by
  rw [graphForm_optical, graphForm, Fintype.sum_prod_type, dotLinks]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [LcW_massWeights]
  change ne a x * F a x * ((ne a x)⁻¹ * opticalCurlB np A a x) = _
  rw [mul_comm (ne a x), mul_assoc, mul_inv_cancel_left₀ (hne a x)]

/-- Równoważność z rzeczywistym układem Maxwella–Plebańskiego z L5,
bez zmiany równań ewolucji ani parametrów ośrodka. -/
theorem opticalDynamics_graph_iff (ne : LinkArray n) (np : PlaqWeight n)
    (A E : ℝ → LinkArray n) :
    OpticalMaxwellDynamics ne np A E ↔
      (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
      (∀ t a x, HasDerivAt (fun s => E s a x)
        (LcW (massWeights ne np) (onLinks (A t)) (a, x)) t) := by
  simp only [OpticalMaxwellDynamics, LcW_massWeights]

/-- Zachowanie zwykłej energii grafowej w czasie ciągłym. -/
theorem graphEnergy_conserved {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hs : ∀ a b x, np a b x = np b a x)
    {A E : ℝ → LinkArray n} (hdyn : OpticalMaxwellDynamics ne np A E) (t : ℝ) :
    weightedLinkEnergy ne (E t) + graphForm (opticalWeights np) (onLinks (A t)) (onLinks (A t)) / 2 =
      weightedLinkEnergy ne (E 0) +
        graphForm (opticalWeights np) (onLinks (A 0)) (onLinks (A 0)) / 2 := by
  rw [← opticalEnergy_graph ne np hs, ← opticalEnergy_graph ne np hs]
  exact opticalMaxwell_energy_conserved hne hs hdyn t

end Mass

section GraphDynamics
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Samą formę na grafie całego stanu zachowuje krok Yee w warunkach L5.
Parametr poprawki jest ustalony na `dt²/4`. -/
theorem stateForm_yee_invariant (dt : ℝ) {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hs : ∀ a b x, np a b x = np b a x)
    (s : LinkArray n × LinkArray n) (k : ℕ) :
    let r := (opticalYeeStep dt ne np)^[k] s
    let c := stateWeights (dt ^ 2 / 4) ne np
    graphForm c (stateValues r.1 r.2) (stateValues r.1 r.2) =
      graphForm c (stateValues s.1 s.2) (stateValues s.1 s.2) := by
  have hh := graphShadow_iter dt hne hs s k
  rw [← shadowEnergy_graph dt ne np hs, ← shadowEnergy_graph dt ne np hs,
    shadowEnergy_state, shadowEnergy_state] at hh
  exact (div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp hh

/-- Każdy rzeczywisty mod własny operatora R63 z masą daje dokładną
trajektorię harmoniczną ciągłych równań L5, również dla wag zmiennych. -/
theorem graph_eigenmode_dynamics (ne : LinkArray n) (np : PlaqWeight n)
    (P : LinkArray n) (ω : ℝ)
    (h : ∀ a x, LcW (massWeights ne np) (onLinks P) (a, x) = ω ^ 2 * P a x) :
    OpticalMaxwellDynamics ne np (fun t a x => Real.cos (ω * t) * P a x)
      (fun t a x => ω * Real.sin (ω * t) * P a x) := by
  rw [opticalDynamics_graph_iff]
  have scale (r : ℝ) (a : Fin 3) (x : Sites n) :
      LcW (massWeights ne np) (onLinks (fun b y => r * P b y)) (a, x) =
        r * (ω ^ 2 * P a x) := by
    rw [← h a x, LcW, LcW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold onLinks
    ring
  constructor
  · intro t a x
    have hd := (((hasDerivAt_id' t).const_mul ω).cos).mul_const (P a x)
    refine hd.congr_deriv ?_
    ring
  · intro t a x
    have hd := ((((hasDerivAt_id' t).const_mul ω).sin).const_mul ω).mul_const (P a x)
    refine hd.congr_deriv ?_
    rw [scale]
    ring

end GraphDynamics

/-! ## Próżnia i jądro operatora -/

section Kernel
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- W próżni składnik korekcyjny jest dokładnie polem podłużnym wyznaczonym
przez dywergencję. Na podprzestrzeni poprzecznej pozostają trzy kopie R63. -/
theorem vacuum_component (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    LcW (opticalWeights (fun _ _ _ => 1)) (onLinks A) (a, x) =
      LcW (torusWeights n) (A a) x - electro (divergence A) a x := by
  rw [LcW_opticalWeights, opticalCurlB_vacuum, weighted_torus_lap]
  exact curl_lap_identity A a x

/-- Dokładny warunek redukcji próżni do trzech laplasjanów skalarnych.
Stała dywergencja jest zerowa dzięki neutralności na torusie. -/
theorem vacuum_scalar_iff (A : LinkArray n) :
    (∀ a x, opticalCurlB (fun _ _ _ => 1) A a x = LcW (torusWeights n) (A a) x) ↔
      divergence A = 0 := by
  simp only [opticalCurlB_vacuum, curl_lap_identity, weighted_torus_lap, sub_eq_self]
  constructor
  · intro h
    have hc := no_slope (divergence A) (by funext a x; exact h a x)
    have hz := divergence_sum A
    rw [Finset.sum_congr rfl (fun x _ => hc x), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hz
    have hcard : (Fintype.card (Sites n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    funext x
    exact (hc x).trans ((mul_eq_zero.mp hz).resolve_left hcard)
  · intro h
    simp [h, electro]

/-- Przy nieujemnym `np` zerowa forma wymusza zerowy strumień na każdej
plakietce o niezerowym mianowniku. Zerowy mianownik w Lean daje wkład zero. -/
theorem optical_form_zero_iff {np : PlaqWeight n}
    (hs : ∀ a b x, np a b x = np b a x) (hnp : ∀ a b x, 0 ≤ np a b x)
    (A : LinkArray n) :
    graphForm (opticalWeights np) (onLinks A) (onLinks A) = 0 ↔
      ∀ a b x, np a b x ≠ 0 → flux A a b x = 0 := by
  rw [graphForm_optical_ibp np hs]
  constructor
  · intro h a b x hn
    have hz := (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hnn (i j : Fin 3) (y : Sites n) :
        0 ≤ flux A i j y * flux A i j y / np i j y :=
      div_nonneg (mul_self_nonneg _) (hnp i j y)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ =>
        hnn i j y)).mp hz a (Finset.mem_univ _)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun y _ => hnn a j y)).mp ha b (Finset.mem_univ _)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn a b y)).mp hb x (Finset.mem_univ _)
    exact mul_self_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right hn)
  · intro h
    have hz (a b : Fin 3) (x : Sites n) : flux A a b x * flux A a b x / np a b x = 0 := by
      by_cases hn : np a b x = 0
      · rw [hn, div_zero]
      · rw [h a b x hn, zero_mul, zero_div]
    simp [hz]

/-- Dla dodatnich, symetrycznych współczynników jądro operatora jest
niezależne od przebiegu współczynnika optycznego. -/
theorem opticalCurlB_zero_iff {np : PlaqWeight n}
    (hs : ∀ a b x, np a b x = np b a x) (hnp : ∀ a b x, 0 < np a b x)
    (A : LinkArray n) : opticalCurlB np A = 0 ↔ flux A = 0 := by
  constructor
  · intro h
    have hz : graphForm (opticalWeights np) (onLinks A) (onLinks A) = 0 := by
      rw [graphForm_optical, h]
      simp [dotLinks]
    have hf := (optical_form_zero_iff hs (fun a b x => (hnp a b x).le) A).mp hz
    funext a b x
    exact hf a b x (hnp a b x).ne'
  · intro h
    funext a x
    simp [opticalCurlB, h]

/-- Jądro dodatniego operatora optycznego składa się dokładnie z gradientów
i trzech stałych składowych harmonicznych. Potencjał po przypięciu jest jedyny. -/
theorem optical_kernel_hodge {np : PlaqWeight n}
    (hs : ∀ a b x, np a b x = np b a x) (hnp : ∀ a b x, 0 < np a b x)
    (A : LinkArray n) :
    opticalCurlB np A = 0 ↔ ∃! p : ScalarField n, (∑ x, p x) = 0 ∧
      ∃ c : Fin 3 → ℝ, ∀ a x, A a x = electro p a x + c a := by
  rw [opticalCurlB_zero_iff hs hnp]
  constructor
  · intro hf
    obtain ⟨p, h0, hp, hd, hm, _, _⟩ := hodge_decompose A
    have hmag : magnetic A = 0 := by
      funext a x
      simp [magnetic, coDiv, diff, hf]
    have hl (a : Fin 3) : lap ((A - electro p) a) = 0 := by
      funext x
      have h := curl_lap_identity (A - electro p) a x
      rw [hm, hmag, hd] at h
      simpa [electro] using h.symm
    refine ⟨p, ⟨h0, fun a => (A - electro p) a 0, ?_⟩, ?_⟩
    · intro a x
      have hk := lap_kernel _ (hl a) x
      change A a x = electro p a x + (A - electro p) a 0
      rw [← hk]
      simp only [Pi.sub_apply]
      ring
    · rintro q ⟨hq, c, hc⟩
      obtain ⟨r, _, hu⟩ := (poisson_iff (divergence A)).mpr (divergence_sum A)
      have hq' : lap q = divergence A := by
        funext x
        simp only [lap, divergence, diff, hc, add_sub_add_right_eq_sub]
      exact (hu q ⟨hq, hq'⟩).trans (hu p ⟨h0, hp⟩).symm
  · rintro ⟨p, ⟨_, c, hc⟩, _⟩
    funext a b x
    simp only [flux, hc, electro, Pi.zero_apply]
    rw [after_comm a b]
    ring

end Kernel

/-! ## Redukcja do jednej składowej i granica grafów nieujemnych -/

section Polarization
variable {n : Fin 3 → ℕ}

/-- Włożenie skalaru w jedną ustaloną składową pola łączy. -/
def polarized (d : Fin 3) (p : ScalarField n) : LinkArray n :=
  fun a x => if a = d then p x else 0

/-- Przewodności bloku diagonalnego. Kierunek własny nie tworzy plakietki. -/
def transverseW (np : PlaqWeight n) (d : Fin 3) : LinkArray n :=
  fun b x => if b = d then 0 else (np d b x)⁻¹

/-- Energia elektryczna jednej polaryzacji z zachowaniem zmiennej masy. -/
theorem weightedLinkEnergy_polarized (ne : LinkArray n) (d : Fin 3) (q : ScalarField n) :
    weightedLinkEnergy ne (polarized d q) = (1 / 2 : ℝ) * ∑ x, ne d x * q x ^ 2 := by
  unfold weightedLinkEnergy
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp [polarized]
  · intro a _ ha
    simp [polarized, ha]

variable [∀ a, NeZero (n a)]

/-- Rozpisanie wiersza operatora na blok skalarny i składniki mieszające osie.
Różnice w drugim składniku obejmują również przestrzenną zmianę wag. -/
theorem opticalCurlB_component (np : PlaqWeight n) (A : LinkArray n)
    (a : Fin 3) (x : Sites n) :
    opticalCurlB np A a x = LcW (siteWeights (transverseW np a)) (A a) x +
      ∑ b, if b = a then 0 else gradient (A b) a x / np a b x -
        gradient (A b) a (before b x) / np a b (before b x) := by
  rw [LcW_siteWeights]
  unfold opticalCurlB divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b = a
  · subst b
    simp [flux, diff, transverseW]
  · simp only [Pi.mul_apply, flux, diff, gradient, electro, transverseW, ite_eq_right h]
    ring

/-- Składowa wzbudzona jest dokładnie skalarnym operatorem R63. -/
theorem opticalCurlB_polarized_self (np : PlaqWeight n) (d : Fin 3) (p : ScalarField n) :
    opticalCurlB np (polarized d p) d = LcW (siteWeights (transverseW np d)) p := by
  funext x
  rw [opticalCurlB_component]
  have hz (b : Fin 3) : (if b = d then 0 else
      gradient (polarized d p b) d x / np d b x -
      gradient (polarized d p b) d (before b x) / np d b (before b x)) = 0 := by
    by_cases h : b = d <;> simp [h, gradient, polarized]
  have hdd : polarized d p d = p := by funext y; simp [polarized]
  simp only [hz, Finset.sum_const_zero, add_zero, hdd]

/-- Dokładny przeciek do innej składowej to różnica ważonej pochodnej
poprzecznej wzdłuż osi polaryzacji. -/
theorem opticalCurlB_polarized_other (np : PlaqWeight n) (d : Fin 3)
    (p : ScalarField n) {a : Fin 3} (ha : a ≠ d) (x : Sites n) :
    opticalCurlB np (polarized d p) a x =
      gradient p a x / np a d x - gradient p a (before d x) / np a d (before d x) := by
  unfold opticalCurlB
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp [flux, polarized, ha, gradient]
  · intro b _ hb
    simp [flux, polarized, ha, hb]

/-- Dokładny warunek zachowania jednej polaryzacji. Wystarcza stałość
ilorazu wzdłuż osi, nawet jeśli licznik i mianownik zmieniają się osobno. -/
theorem polarized_reduction_iff (np : PlaqWeight n) (d : Fin 3) (p : ScalarField n) :
    opticalCurlB np (polarized d p) = polarized d (LcW (siteWeights (transverseW np d)) p) ↔
      ∀ a, a ≠ d → ∀ x, gradient p a x / np a d x =
        gradient p a (before d x) / np a d (before d x) := by
  constructor
  · intro h a ha x
    apply sub_eq_zero.mp
    rw [← opticalCurlB_polarized_other np d p ha, h]
    simp [polarized, ha]
  · intro h
    funext a x
    by_cases ha : a = d
    · subst a
      rw [opticalCurlB_polarized_self]
      simp [polarized]
    · rw [opticalCurlB_polarized_other np d p ha, h a ha x, sub_self]
      simp [polarized, ha]

/-- Blok formy kwadratowej działa na skalarach bez hipotezy o przecieku. -/
theorem graphForm_polarized (np : PlaqWeight n) (d : Fin 3) (p q : ScalarField n) :
    graphForm (opticalWeights np) (onLinks (polarized d p)) (onLinks (polarized d q)) =
      graphForm (siteWeights (transverseW np d)) p q := by
  rw [graphForm_optical]
  unfold dotLinks
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · rw [opticalCurlB_polarized_self]
    simp [polarized, graphForm]
  · intro a _ ha
    simp [polarized, ha]

/-- Dodatnie współczynniki plakietek dają nieujemne wagi par węzłów i ściśle
dodatnie wagi na wszystkich łączach poprzecznych do polaryzacji. -/
theorem transverseW_positive {np : PlaqWeight n} (hnp : ∀ a b x, 0 < np a b x)
    (d : Fin 3) :
    (∀ x y, 0 ≤ siteWeights (transverseW np d) x y) ∧
    ∀ b, b ≠ d → ∀ x, 0 < siteWeights (transverseW np d) x (after b x) := by
  have hw (b : Fin 3) (x : Sites n) : 0 ≤ transverseW np d b x :=
    ite_nonneg le_rfl (inv_nonneg.mpr (hnp _ _ _).le)
  refine ⟨siteWeights_nonneg hw, fun b hb x => siteWeights_pos_on_link hw b x ?_⟩
  rw [transverseW, ite_eq_right hb]
  exact inv_pos.mpr (hnp _ _ _)

/-- Dla pól o jednej polaryzacji cała energia sprowadza się do masy skalarnej
i energii różnic poprzecznych, również przy niejednorodnym `np`. -/
theorem opticalEnergy_polarized (ne : LinkArray n) (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (d : Fin 3) (p q : ScalarField n) :
    opticalEnergy ne np (polarized d p) (polarized d q) =
      (1 / 2 : ℝ) * (∑ x, ne d x * q x ^ 2) +
      graphForm (siteWeights (transverseW np d)) p p / 2 := by
  rw [opticalEnergy_graph ne np hs, weightedLinkEnergy_polarized, graphForm_polarized]

/-- Dokładna poprawka do energii w tej samej reprezentacji skalarnej. -/
theorem shadowEnergy_polarized (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (hs : ∀ a b x, np a b x = np b a x) (d : Fin 3) (p q : ScalarField n) :
    shadowEnergy dt ne np (polarized d p) (polarized d q) =
      (1 / 2 : ℝ) * (∑ x, ne d x * q x ^ 2) +
      graphForm (siteWeights (transverseW np d)) p p / 2 -
      (dt ^ 2 / 8) * graphForm (siteWeights (transverseW np d)) q q := by
  rw [shadowEnergy_graph dt ne np hs, graphShadow, weightedLinkEnergy_polarized,
    graphForm_polarized, graphForm_polarized]

end Polarization

section Classification
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Rozłączna suma trzech grafów skalarnych na kopiach torusa. -/
def axisBlocks (np : PlaqWeight n) (i j : LinkVertex n) : ℝ :=
  if i.1 = j.1 then siteWeights (transverseW np i.1) i.2 j.2 else 0

/-- Przy nieujemnych parametrach wszystkie wagi grafu blokowego są nieujemne. -/
theorem axisBlocks_nonneg {np : PlaqWeight n} (hnp : ∀ a b x, 0 ≤ np a b x)
    (i j : LinkVertex n) : 0 ≤ axisBlocks np i j := by
  apply ite_nonneg _ le_rfl
  exact siteWeights_nonneg (w := transverseW np i.1)
    (fun b x => ite_nonneg le_rfl (inv_nonneg.mpr (hnp _ b x))) _ _

/-- Operator grafu blokowego to dokładnie trzy niezależne operatory skalarne. -/
theorem LcW_axisBlocks (np : PlaqWeight n) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    LcW (axisBlocks np) (onLinks A) (a, x) = LcW (siteWeights (transverseW np a)) (A a) x := by
  unfold LcW
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [axisBlocks, onLinks]
  · intro b _ h
    simp [axisBlocks, Ne.symm h]

/-- Brak sprzężenia dwóch różnych nietrywialnych osi. Dopuszczamy zerowe
mianowniki, interpretowane dokładnie tak jak w `opticalCurlB` z L5. -/
def NoMixedPlaquettes {n : Fin 3 → ℕ} (np : PlaqWeight n) : Prop :=
  ∀ a b, a ≠ b → 1 < n a → 1 < n b → ∀ x, np a b x = 0

/-- Po wyłączeniu wszystkich nieosobliwych plakietek pełny operator
rzeczywiście rozszczepia się na trzy bloki, bez założenia symetrii. -/
theorem axisBlocks_exact {np : PlaqWeight n} (h : NoMixedPlaquettes np) (A : LinkArray n) :
    LcW (axisBlocks np) (onLinks A) = onLinks (opticalCurlB np A) := by
  funext i
  obtain ⟨a, x⟩ := i
  rw [LcW_axisBlocks]
  change _ = opticalCurlB np A a x
  rw [opticalCurlB_component]
  symm
  apply add_eq_left.mpr
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : b = a
  · rw [ite_eq_left hab]
  rw [ite_eq_right hab]
  by_cases ha : 1 < n a
  · by_cases hb : 1 < n b
    · simp [h a b (Ne.symm hab) ha hb]
    · rw [before_eq_of_short hb, sub_self]
  · simp [gradient, after_eq_of_short ha]

/-- Klasyfikacja także dla nieujemnych `np` z zerami i bez symetrii.
Zgodność samej formy z jakimś nieujemnym grafem wymusza brak sprzężeń.
Wtedy graf blokowy realizuje nawet równość operatorów. -/
theorem nonneg_form_iff_no_mixed {np : PlaqWeight n} (hnp : ∀ a b x, 0 ≤ np a b x) :
    (∃ c : LinkVertex n → LinkVertex n → ℝ, (∀ i j, 0 ≤ c i j) ∧
      ∀ A : LinkArray n, graphForm c (onLinks A) (onLinks A) =
        dotLinks A (opticalCurlB np A)) ↔ NoMixedPlaquettes np := by
  constructor
  · intro h a b hab ha hb x
    by_contra hn
    have hp : 0 < np a b x := lt_of_le_of_ne (hnp a b x) (Ne.symm hn)
    exact no_nonneg_optical_form np hab ha hb x
      (add_pos_of_pos_of_nonneg (inv_pos.mpr hp) (inv_nonneg.mpr (hnp b a x))) h
  · intro h
    refine ⟨axisBlocks np, axisBlocks_nonneg hnp, fun A => ?_⟩
    rw [graphForm, axisBlocks_exact h, onLinks_dot]

/-- Przy dodatnim współczynniku optycznym reprezentacja przez nieujemny graf
jest możliwa dokładnie na torusie z co najwyżej jedną osią o okresie większym
od jednego. Warunek dotyczy pełnej przestrzeni pól łączy. -/
theorem positive_medium_nonneg_iff {np : PlaqWeight n} (hnp : ∀ a b x, 0 < np a b x) :
    (∃ c : LinkVertex n → LinkVertex n → ℝ, (∀ i j, 0 ≤ c i j) ∧
      ∀ A : LinkArray n, graphForm c (onLinks A) (onLinks A) =
        dotLinks A (opticalCurlB np A)) ↔
      ∀ a b, 1 < n a → 1 < n b → a = b := by
  rw [nonneg_form_iff_no_mixed (fun a b x => (hnp a b x).le)]
  constructor
  · intro h a b ha hb
    by_contra hab
    exact (hnp a b 0).ne' (h a b hab ha hb 0)
  · intro h a b hab ha hb
    exact (hab (h a b ha hb)).elim

/-- Dla dodatnich parametrów także *sama energia magnetyczna* nie daje się
zapisać przez nieujemny graf na łączach w dwóch lub trzech aktywnych wymiarach.
Wynik obejmuje tablice `np` bez symetrii. -/
theorem positive_magnetic_energy_iff (ne : LinkArray n) {np : PlaqWeight n}
    (hnp : ∀ a b x, 0 < np a b x) :
    (∃ c : LinkVertex n → LinkVertex n → ℝ, (∀ i j, 0 ≤ c i j) ∧
      ∀ A : LinkArray n, graphForm c (onLinks A) (onLinks A) =
        2 * opticalEnergy ne np A 0) ↔
      ∀ a b, 1 < n a → 1 < n b → a = b := by
  have hp (a b : Fin 3) (x : Sites n) : 0 < reciprocalAverage np a b x :=
    inv_pos.mpr (div_pos (add_pos (inv_pos.mpr (hnp a b x)) (inv_pos.mpr (hnp b a x)))
      (by norm_num))
  have he (A : LinkArray n) :
      2 * opticalEnergy ne np A 0 = dotLinks A (opticalCurlB (reciprocalAverage np) A) := by
    rw [← graphForm_optical, graphForm_flux_all]
    simp only [opticalEnergy, sq, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    ring
  simp_rw [he]
  exact positive_medium_nonneg_iff hp

end Classification

/-! ## Polaryzacja zachowana w dynamice ciągłej i dyskretnej -/

section AxialSector
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Stałość wzdłuż pojedynczej osi. W płaszczyznach poprzecznych dozwolona
jest pełna niejednorodność. -/
def Axial (d : Fin 3) (p : ScalarField n) : Prop :=
  ∀ x, p (before d x) = p x

/-- Równoważna wersja stałości z przesunięciem dodatnim. -/
theorem axial_after {d : Fin 3} {p : ScalarField n} (hp : Axial d p) (x : Sites n) :
    p (after d x) = p x := by
  have h := hp (after d x)
  rw [show before d (after d x) = x from (translation (n := n) d).symm_apply_apply x] at h
  exact h.symm

/-- Minimalny warunek na ośrodek dla zachowania polaryzacji wszystkich
profili stałych wzdłuż `d`. Istotne są tylko niejednoelementowe osie poprzeczne.
Konieczność wykrywa funkcja próbna zależna od jednej współrzędnej. -/
theorem axial_polarization_iff (np : PlaqWeight n) (d : Fin 3) :
    (∀ p : ScalarField n, Axial d p → opticalCurlB np (polarized d p) =
      polarized d (LcW (siteWeights (transverseW np d)) p)) ↔
      ∀ a, a ≠ d → 1 < n a → Axial d (np a d) := by
  constructor
  · intro h a ha hn x
    let p : ScalarField n := fun y => if y a = x a then 0 else 1
    have hp : Axial d p := by
      intro y
      simp only [p, before, Function.update_of_ne ha]
    have hg : gradient p a x = 1 := by simp [gradient, p, after_coord_ne hn x]
    have hg' : gradient p a (before d x) = gradient p a x := by
      unfold gradient
      rw [after_before_comm, hp, hp]
    have hc := (polarized_reduction_iff np d p).mp (h p hp) a ha x
    rw [hg', hg, one_div, one_div] at hc
    exact (inv_injective hc).symm
  · intro h p hp
    apply (polarized_reduction_iff np d p).mpr
    intro a ha x
    by_cases hn : 1 < n a
    · unfold gradient
      rw [after_before_comm, hp, hp, h a ha hn]
    · simp [gradient, after_eq_of_short hn]

/-- Wystarczający warunek braku przecieku, tylko dla kolumny `np` potrzebnej
w równaniach pozostałych składowych. -/
theorem axial_curl {np : PlaqWeight n} {d : Fin 3} {p : ScalarField n}
    (hp : Axial d p) (hc : ∀ a, a ≠ d → 1 < n a → Axial d (np a d)) :
    opticalCurlB np (polarized d p) = polarized d (LcW (siteWeights (transverseW np d)) p) :=
  (axial_polarization_iff np d).mpr hc p hp

/-- Gdy skalar jest stały wzdłuż osi, przewodność w kierunku własnym
można również wybrać jako `1 / np d d x`. Dla dodatnich `np` daje to
dodatnie przewodności na wszystkich łączach torusa, bez wyjątku. -/
theorem axial_full_LcW (np : PlaqWeight n) {d : Fin 3} {p : ScalarField n}
    (hp : Axial d p) :
    LcW (siteWeights (transverseW np d)) p =
      LcW (siteWeights (fun b x => (np d b x)⁻¹)) p := by
  rw [LcW_siteWeights, LcW_siteWeights]
  congr 1
  funext b x
  by_cases h : b = d
  · subst b
    simp [electro, axial_after hp]
  · simp [transverseW, h]

/-- Postać operatorowa redukcji z dodatnimi przewodnościami w każdym kierunku. -/
theorem axial_positive_reduction {np : PlaqWeight n} {d : Fin 3} {p : ScalarField n}
    (hnp : ∀ b x, 0 < np d b x) (hp : Axial d p)
    (hc : ∀ a, a ≠ d → 1 < n a → Axial d (np a d)) :
    let w : LinkArray n := fun b x => (np d b x)⁻¹
    (∀ x y, 0 ≤ siteWeights w x y) ∧ (∀ b x, 0 < siteWeights w x (after b x)) ∧
      opticalCurlB np (polarized d p) = polarized d (LcW (siteWeights w) p) := by
  intro w
  have hw (b : Fin 3) (x : Sites n) : 0 < w b x := inv_pos.mpr (hnp _ _)
  have hw' (b : Fin 3) (x : Sites n) := (hw b x).le
  refine ⟨siteWeights_nonneg hw', fun b x => siteWeights_pos_on_link hw' b x (hw b x), ?_⟩
  rw [axial_curl hp hc, axial_full_LcW np hp]

/-- Prawo Gaussa przy jednej polaryzacji z masą stałą tylko w kierunku osi. -/
theorem axial_gauss {ne : LinkArray n} {d : Fin 3} {q : ScalarField n}
    (he : Axial d (ne d)) (hq : Axial d q) :
    opticalGauss ne (polarized d q) = 0 := by
  funext x
  simp only [opticalGauss, divergence, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : a = d
  · subst a
    simp [diff, polarized, he x, hq x]
  · simp [diff, polarized, h]

/-- Minimalny warunek na masę elektryczną dla automatycznego prawa Gaussa
wszystkich profili osiowych. Do sprawdzenia konieczności wystarcza stała jeden. -/
theorem axial_gauss_iff (ne : LinkArray n) (d : Fin 3) :
    (∀ q : ScalarField n, Axial d q → opticalGauss ne (polarized d q) = 0) ↔
      Axial d (ne d) := by
  constructor
  · intro h x
    have hz := congrFun (h (fun _ => 1) (fun _ => rfl)) x
    unfold opticalGauss divergence at hz
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)] at hz
    · symm
      simpa [diff, polarized, sub_eq_zero] using hz
    · intro a _ ha
      simp [diff, polarized, ha]
  · exact fun he _ hq => axial_gauss he hq

/-- Skalarna prawa strona równania pola elektrycznego dla danej polaryzacji. -/
def scalarForce (ne : LinkArray n) (np : PlaqWeight n) (d : Fin 3)
    (p : ScalarField n) : ScalarField n :=
  fun x => (ne d x)⁻¹ * LcW (siteWeights (transverseW np d)) p x

/-- Ważony operator różnicowy zachowuje stałość wzdłuż osi,
jeśli każda aktywna przewodność poprzeczna ma tę własność. -/
theorem axial_LcW {d : Fin 3} {w : LinkArray n} {p : ScalarField n}
    (hw : ∀ a, a ≠ d → 1 < n a → Axial d (w a)) (hp : Axial d p) :
    Axial d (LcW (siteWeights w) p) := by
  rw [LcW_siteWeights]
  intro x
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (y : Sites n) : (w * electro p) a (before d y) = (w * electro p) a y := by
    by_cases ha : a = d
    · subst a
      simp [electro, axial_after hp]
    by_cases hn : 1 < n a
    · simp only [Pi.mul_apply, electro, after_before_comm a d, hp _, hw a ha hn _]
    · simp [electro, after_eq_of_short hn]
  unfold diff
  rw [before_comm d a x, h, h]

/-- Domknięcie sektora skalarnego pod działaniem operatora z masą `ne`. -/
theorem scalarForce_axial {ne : LinkArray n} {np : PlaqWeight n} {d : Fin 3}
    {p : ScalarField n} (he : Axial d (ne d))
    (hr : ∀ a, a ≠ d → 1 < n a → Axial d (np d a)) (hp : Axial d p) :
    Axial d (scalarForce ne np d p) := by
  have hw (a : Fin 3) (ha : a ≠ d) (hn : 1 < n a) : Axial d (transverseW np d a) := by
    intro x
    simp only [transverseW, ite_eq_right ha, hr a ha hn x]
  intro x
  unfold scalarForce
  rw [he x, axial_LcW hw hp x]

/-- Równania skalarne są równoważne równaniom L5 dla pól tej polaryzacji.
Hipotezy o masie nie są potrzebne do samej równoważności. -/
theorem axial_dynamics_iff (ne : LinkArray n) {np : PlaqWeight n} {d : Fin 3}
    (hc : ∀ a, a ≠ d → 1 < n a → Axial d (np a d)) (p q : ℝ → ScalarField n)
    (hp : ∀ t, Axial d (p t)) :
    OpticalMaxwellDynamics ne np (fun t => polarized d (p t)) (fun t => polarized d (q t)) ↔
      (∀ t x, HasDerivAt (fun s => p s x) (-q t x) t) ∧
      (∀ t x, HasDerivAt (fun s => q s x) (scalarForce ne np d (p t) x) t) := by
  constructor
  · intro h
    constructor
    · intro t x
      simpa [polarized] using h.1 t d x
    · intro t x
      have hw := h.2 t d x
      rw [axial_curl (hp t) hc] at hw
      simpa [polarized, scalarForce] using hw
  · rintro ⟨ha, he⟩
    constructor
    · intro t a x
      by_cases h : a = d
      · subst a
        simpa [polarized] using ha t x
      · simpa [polarized, h] using hasDerivAt_const t (0 : ℝ)
    · intro t a x
      rw [axial_curl (hp t) hc]
      by_cases h : a = d
      · subst a
        simpa [polarized, scalarForce] using he t x
      · simpa [polarized, h] using hasDerivAt_const t (0 : ℝ)

end AxialSector

section AxialYee
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Krok skalarny z rzeczywistą masą i ważonym laplasjanem na węzłach. -/
def scalarYeeStep (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (d : Fin 3)
    (s : ScalarField n × ScalarField n) : ScalarField n × ScalarField n :=
  let pH : ScalarField n := fun x => s.1 x - dt / 2 * s.2 x
  let q' : ScalarField n := fun x => s.2 x + dt * scalarForce ne np d pH x
  (fun x => pH x - dt / 2 * q' x, q')

/-- Jedna iteracja skalarna zachowuje sektor osiowy. Po podniesieniu jest to
dokładnie krok `opticalYeeStep`. Wystarcza stałość aktywnych wag w wierszu
i kolumnie osi polaryzacji, bez wymagania globalnej symetrii. -/
theorem axial_yee_step (dt : ℝ) {ne : LinkArray n} {np : PlaqWeight n} {d : Fin 3}
    (he : Axial d (ne d)) (hr : ∀ a, a ≠ d → 1 < n a → Axial d (np d a))
    (hc : ∀ a, a ≠ d → 1 < n a → Axial d (np a d)) (s : ScalarField n × ScalarField n)
    (hp : Axial d s.1) (hq : Axial d s.2) :
    let r := scalarYeeStep dt ne np d s
    Axial d r.1 ∧ Axial d r.2 ∧
      opticalYeeStep dt ne np (polarized d s.1, polarized d s.2) =
        (polarized d r.1, polarized d r.2) := by
  let pH : ScalarField n := fun x => s.1 x - dt / 2 * s.2 x
  let q' : ScalarField n := fun x => s.2 x + dt * scalarForce ne np d pH x
  have hh : Axial d pH := by
    intro x
    simp only [pH, hp x, hq x]
  have hq' : Axial d q' := by
    intro x
    simp only [q', hq x, scalarForce_axial he hr hh x]
  have hp' : Axial d (fun x => pH x - dt / 2 * q' x) := by
    intro x
    simp only [hh x, hq' x]
  have drift (p q : ScalarField n) :
      (fun a x => polarized d p a x - dt / 2 * polarized d q a x) =
        polarized d (fun x => p x - dt / 2 * q x) := by
    funext a x
    by_cases h : a = d <;> simp [polarized, h]
  have kick : (fun a x => polarized d s.2 a x +
      dt * ((ne a x)⁻¹ * opticalCurlB np (polarized d pH) a x)) = polarized d q' := by
    rw [axial_curl hh hc]
    funext a x
    by_cases h : a = d <;> simp [h, polarized, q', scalarForce]
  refine ⟨hp', hq', ?_⟩
  unfold opticalYeeStep
  dsimp only
  have hhalf (a : Fin 3) (x : Sites n) : polarized d s.1 a x - dt / 2 * polarized d s.2 a x =
      polarized d pH a x := congrFun (congrFun (drift s.1 s.2) a) x
  have hk (a : Fin 3) (x : Sites n) : polarized d s.2 a x +
      dt * ((ne a x)⁻¹ * opticalCurlB np (polarized d pH) a x) = polarized d q' a x :=
    congrFun (congrFun kick a) x
  simp only [hhalf, hk]
  exact Prod.ext (drift pH q') rfl

/-- Przemienność włożenia z dowolną liczbą kroków. W szczególności warunek
braku przecieku jest zachowany w całej trajektorii dyskretnej. -/
theorem axial_yee_iter (dt : ℝ) {ne : LinkArray n} {np : PlaqWeight n} {d : Fin 3}
    (he : Axial d (ne d)) (hr : ∀ a, a ≠ d → 1 < n a → Axial d (np d a))
    (hc : ∀ a, a ≠ d → 1 < n a → Axial d (np a d)) (s : ScalarField n × ScalarField n)
    (hp : Axial d s.1) (hq : Axial d s.2) (k : ℕ) :
    let r := (scalarYeeStep dt ne np d)^[k] s
    Axial d r.1 ∧ Axial d r.2 ∧
      (opticalYeeStep dt ne np)^[k] (polarized d s.1, polarized d s.2) =
        (polarized d r.1, polarized d r.2) := by
  induction k with
  | zero => exact ⟨hp, hq, rfl⟩
  | succ k ih =>
    obtain ⟨hp', hq', hstep⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep]
    exact axial_yee_step dt he hr hc _ hp' hq'

end AxialYee

open SeedCore.L5_SUNConfinementAndOpticalMetric

/-! ## Przykład na torusie 2 × 2 × 2

Wartości potencjału 0 i −3/10 przy γ = 1 dają wskaźniki 1 i 2.
Próbkujemy tę samą funkcję w początku łącza i plakietki. To konkretny
wybór dyskretyzacji. Ogólne równania dopuszczają także inne współczynniki.
-/

/-- Torus o ośmiu węzłach. Obie orientacje wzdłuż osi prowadzą do tego samego sąsiada. -/
abbrev demoDims : Fin 3 → ℕ := fun _ => 2

/-- Dwuwarstwowy współczynnik załamania obliczony z metryki L5. -/
def demoIndex (x : Sites demoDims) : ℝ :=
  opticalIndex 1 (if x 0 = 0 then 0 else -(3 / 10 : ℝ))

/-- Próbka na początku każdego dodatniego łącza. -/
def demoNe : LinkArray demoDims := fun _ x => demoIndex x

/-- Próbka w węźle bazowym każdej plakietki. -/
def demoNp : PlaqWeight demoDims := fun _ _ x => demoIndex x

/-- Profil niezależny od osi polaryzacji 1. -/
def demoP (x : Sites demoDims) : ℝ := if x 0 = 0 then 2 else -1

/-- Wartości wskaźnika załamania wynikają z definicji, bez przybliżeń dziesiętnych. -/
theorem demoIndex_eval (x : Sites demoDims) :
    demoIndex x = if x 0 = 0 then 1 else 2 := by
  by_cases h : x 0 = 0
  · simp [demoIndex, opticalIndex, h]
  · have hs : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    norm_num [demoIndex, opticalIndex, h, hs]

/-- Obie tablice są dodatnie i rzeczywiście niejednorodne. -/
theorem demo_medium :
    (∀ a x, 0 < demoNe a x) ∧ (∀ a b x, 0 < demoNp a b x) ∧
    demoNe 1 0 = 1 ∧ demoNe 1 (after 0 0) = 2 ∧
    demoNp 1 0 0 = 1 ∧ demoNp 1 0 (after 0 0) = 2 := by
  have hp (x : Sites demoDims) : 0 < demoIndex x := by
    rw [demoIndex_eval]
    split <;> norm_num
  have h : after 0 (0 : Sites demoDims) 0 ≠ 0 := by decide
  exact ⟨fun _ => hp, fun _ _ => hp, by simp [demoNe, demoIndex_eval],
    by simp [demoNe, demoIndex_eval, h], by simp [demoNp, demoIndex_eval],
    by simp [demoNp, demoIndex_eval, h]⟩

/-- Warunki stałości wzdłuż polaryzacji zachodzą mimo zmiany warstwy na osi 0. -/
theorem demo_axial :
    Axial 1 demoP ∧ Axial 1 (demoNe 1) ∧ ∀ a, a ≠ 1 → 1 < demoDims a → Axial 1 (demoNp a 1) := by
  have hp : Axial 1 demoP := by
    intro x
    simp [demoP, before]
  have hi : Axial 1 demoIndex := by
    intro x
    simp [demoIndex_eval, before]
  exact ⟨hp, hi, fun _ _ _ => hi⟩

/-- Dokładny mod własny zmiennego laplasjanu R63 względem masy `ne`.
Współczynnik 9/4 uwzględnia obie krawędzie przy okresie dwa. -/
theorem demo_scalar_eigen (x : Sites demoDims) :
    LcW (siteWeights (transverseW demoNp 1)) demoP x =
      (3 / 2 : ℝ) ^ 2 * demoNe 1 x * demoP x := by
  rw [LcW_siteWeights]
  unfold divergence
  rw [Fin.sum_univ_three]
  have hx : x 0 = 0 ∨ x 0 = 1 := by
    have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    exact h (x 0)
  rcases hx with hx | hx <;>
    norm_num [diff, electro, transverseW, demoP, demoNp, demoNe, demoIndex_eval,
      after, before, hx]

/-- Po włożeniu otrzymujemy ścisły mod L5 przy niejednorodnych `ne` i `np`. -/
theorem demo_full_eigen (a : Fin 3) (x : Sites demoDims) :
    (demoNe a x)⁻¹ * opticalCurlB demoNp (polarized 1 demoP) a x =
      (3 / 2 : ℝ) ^ 2 * polarized 1 demoP a x := by
  rw [axial_curl demo_axial.1 demo_axial.2.2]
  by_cases h : a = 1
  · subst a
    simp only [polarized, ↓reduceIte, demo_scalar_eigen]
    have hn := (demo_medium.1 1 x).ne'
    field_simp
  · simp [polarized, h]

/-- Ten sam ośrodek nie dopuszcza zastąpienia pełnej formy grafem nieujemnym. -/
theorem demo_no_nonnegative_graph :
    ¬ ∃ c : LinkVertex demoDims → LinkVertex demoDims → ℝ, (∀ i j, 0 ≤ c i j) ∧
      ∀ A : LinkArray demoDims, graphForm c (onLinks A) (onLinks A) =
        dotLinks A (opticalCurlB demoNp A) := by
  intro h
  have he := (positive_medium_nonneg_iff demo_medium.2.1).mp h 0 1 (by decide) (by decide)
  exact (by decide : (0 : Fin 3) ≠ 1) he

/-- Suma ważona kwadratów na ośmiu węzłach. Przesunięcie o 1 w osi 0
zamienia warstwy, dlatego każda para ma tę samą masę 6. -/
theorem demo_weighted_norm :
    (∑ x, demoNe 1 x * demoP x ^ 2) = 24 := by
  let v (x : Sites demoDims) := demoNe 1 x * demoP x ^ 2
  have hp (x : Sites demoDims) : v x + v (after 0 x) = 6 := by
    have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases h (x 0) with hx | hx <;>
      norm_num [v, demoP, demoNe, demoIndex_eval, after, hx]
  have hc : Fintype.card (Sites demoDims) = 8 := by
    change Fintype.card (Fin 3 → Fin 2) = 8
    simp
  have ht : (∑ x, v (after 0 x)) = ∑ x, v x :=
    Equiv.sum_comp (translation (n := demoDims) 0) v
  have hsum : (∑ x, v x) + (∑ x, v (after 0 x)) = 48 := by
    rw [← Finset.sum_add_distrib]
    norm_num [hp, hc]
  rw [ht] at hsum
  change (∑ x, v x) = 24
  linarith

/-- Niezerowa wartość pełnej formy magnetycznej na modzie. -/
theorem demo_graph_value :
    graphForm (opticalWeights demoNp) (onLinks (polarized 1 demoP))
      (onLinks (polarized 1 demoP)) = 54 := by
  rw [graphForm_polarized]
  calc
    _ = (3 / 2 : ℝ) ^ 2 * ∑ x, demoNe 1 x * demoP x ^ 2 := by
      rw [graphForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [demo_scalar_eigen]
      ring
    _ = 54 := by rw [demo_weighted_norm]; norm_num

/-- Dla stanu o obu częściach niezerowych energia elektryczna wynosi 12,
magnetyczna 27, a poprawka dyskretna 3. -/
theorem demo_energies :
    opticalEnergy demoNe demoNp (polarized 1 demoP) (polarized 1 demoP) = 39 ∧
    shadowEnergy (2 / 3) demoNe demoNp (polarized 1 demoP) (polarized 1 demoP) = 36 := by
  have hs : ∀ a b x, demoNp a b x = demoNp b a x := fun _ _ _ => rfl
  rw [opticalEnergy_graph demoNe demoNp hs, shadowEnergy_graph _ demoNe demoNp hs, graphShadow,
    demo_graph_value, weightedLinkEnergy_polarized, demo_weighted_norm]
  norm_num

/-- Sprawdzenie dynamiki dyskretnej na wszystkich iteracjach przy `dt = 2/3`.
Kąt jednego kroku wynosi π/3, a częstość ciągła 3/2. -/
theorem demo_yee_iter (k : ℕ) :
    let P := polarized 1 demoP
    (opticalYeeStep (2 / 3) demoNe demoNp)^[k] (P, 0) =
      (fun a x => Real.cos ((k : ℝ) * (Real.pi / 3)) * P a x,
       fun a x => ((3 / 2 : ℝ) / Real.cos (Real.pi / 3 / 2)) *
         Real.sin ((k : ℝ) * (Real.pi / 3)) * P a x) := by
  have hθ : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  exact opticalYeeStep_eigenmode_iter (2 / 3) (3 / 2) (Real.pi / 3)
    demoNe demoNp (polarized 1 demoP) demo_full_eigen
    (by rw [hθ, Real.sin_pi_div_six]; norm_num)
    (by rw [hθ, Real.cos_pi_div_six]; positivity) k

/-- Waga narożnika ma rzeczywiście znak ujemny, odczytany w pierwszej warstwie. -/
theorem demo_negative_corner :
    opticalWeights demoNp (1, 0) (0, after 1 0) = -1 := by
  rw [opticalWeights_corner demoNp (by decide : (1 : Fin 3) ≠ 0) (by decide) (by decide)]
  simp [demoNp, demoIndex_eval]

/-- Przebieg ciągły tego samego modu. Wartość własna 9/4 daje ω = 3/2. -/
theorem demo_continuous :
    OpticalMaxwellDynamics demoNe demoNp
      (fun t a x => Real.cos (3 / 2 * t) * polarized 1 demoP a x)
      (fun t a x => (3 / 2) * Real.sin (3 / 2 * t) * polarized 1 demoP a x) := by
  apply graph_eigenmode_dynamics demoNe demoNp (polarized 1 demoP) (3 / 2)
  intro a x
  rw [LcW_massWeights]
  exact demo_full_eigen a x

/-- Jedna próbka ośrodka łączy dokładną wartość własną z obiema energiami.
Częstość wynosi 3/2. Energia zmodyfikowana dotyczy kroku 2/3. -/
theorem optical_cube_witness :
    (∀ a x, (demoNe a x)⁻¹ * opticalCurlB demoNp (polarized 1 demoP) a x =
      (9 / 4 : ℝ) * polarized 1 demoP a x) ∧
    opticalEnergy demoNe demoNp (polarized 1 demoP) (polarized 1 demoP) = 39 ∧
    shadowEnergy (2 / 3) demoNe demoNp (polarized 1 demoP) (polarized 1 demoP) = 36 := by
  refine ⟨fun a x => ?_, demo_energies⟩
  rw [demo_full_eigen]
  ring

/-! ## Audyt zależności -/

#print axioms LinkVertex
#print axioms onLinks
#print axioms onLinks_surjective
#print axioms unitLink
#print axioms onLinks_dot
#print axioms unitLink_dot
#print axioms opticalEntry
#print axioms opticalWeights
#print axioms flux_unitLink_sum
#print axioms opticalEntry_apply
#print axioms opticalEntry_row_zero
#print axioms LcW_opticalWeights
#print axioms opticalEntry_incidence
#print axioms opticalWeights_symmetric
#print axioms graphForm_optical
#print axioms graphForm_optical_ibp
#print axioms optical_pairs_bilinear
#print axioms optical_pairs_quadratic
#print axioms optical_graph_psd
#print axioms after_coord_ne
#print axioms after_eq_of_short
#print axioms before_eq_of_short
#print axioms opticalWeights_corner
#print axioms opticalWeights_corner_reverse
#print axioms no_nonneg_optical_form
#print axioms optical_ibp_iff_symmetric
#print axioms reciprocalAverage
#print axioms reciprocalAverage_symmetric
#print axioms reciprocalAverage_eq
#print axioms flux_form_average
#print axioms graphForm_flux_all
#print axioms opticalGauss_electro
#print axioms opticalEnergy_graph
#print axioms opticalEnergy_electro
#print axioms graphShadow
#print axioms shadowEnergy_graph
#print axioms graphShadow_iter
#print axioms flux_sub_electro
#print axioms optical_hodge_split
#print axioms StateVertex
#print axioms stateValues
#print axioms stateWeights
#print axioms stateWeights_symmetric
#print axioms LcW_state_A
#print axioms LcW_state_E
#print axioms graphForm_state
#print axioms opticalEnergy_state
#print axioms shadowEnergy_state
#print axioms massWeights
#print axioms LcW_massWeights
#print axioms massWeights_balance
#print axioms graphForm_mass_balance
#print axioms opticalDynamics_graph_iff
#print axioms graphEnergy_conserved
#print axioms stateForm_yee_invariant
#print axioms graph_eigenmode_dynamics
#print axioms vacuum_component
#print axioms vacuum_scalar_iff
#print axioms optical_form_zero_iff
#print axioms opticalCurlB_zero_iff
#print axioms optical_kernel_hodge
#print axioms polarized
#print axioms transverseW
#print axioms weightedLinkEnergy_polarized
#print axioms opticalCurlB_component
#print axioms opticalCurlB_polarized_self
#print axioms opticalCurlB_polarized_other
#print axioms polarized_reduction_iff
#print axioms graphForm_polarized
#print axioms transverseW_positive
#print axioms opticalEnergy_polarized
#print axioms shadowEnergy_polarized
#print axioms axisBlocks
#print axioms axisBlocks_nonneg
#print axioms LcW_axisBlocks
#print axioms NoMixedPlaquettes
#print axioms axisBlocks_exact
#print axioms nonneg_form_iff_no_mixed
#print axioms positive_medium_nonneg_iff
#print axioms positive_magnetic_energy_iff
#print axioms Axial
#print axioms axial_after
#print axioms axial_polarization_iff
#print axioms axial_curl
#print axioms axial_full_LcW
#print axioms axial_positive_reduction
#print axioms axial_gauss
#print axioms axial_gauss_iff
#print axioms scalarForce
#print axioms axial_LcW
#print axioms scalarForce_axial
#print axioms axial_dynamics_iff
#print axioms scalarYeeStep
#print axioms axial_yee_step
#print axioms axial_yee_iter
#print axioms demoDims
#print axioms demoIndex
#print axioms demoNe
#print axioms demoNp
#print axioms demoP
#print axioms demoIndex_eval
#print axioms demo_medium
#print axioms demo_axial
#print axioms demo_scalar_eigen
#print axioms demo_full_eigen
#print axioms demo_no_nonnegative_graph
#print axioms demo_weighted_norm
#print axioms demo_graph_value
#print axioms demo_energies
#print axioms demo_yee_iter
#print axioms demo_negative_corner
#print axioms demo_continuous
#print axioms optical_cube_witness

end SeedCore.L5_R63Optical
