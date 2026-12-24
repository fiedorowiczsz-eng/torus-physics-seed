import SeedCore.L3_BondTransferAndWeightedLaplacian

/-!
# R63 i ważona teoria Hodge'a na torusie (L3)

W 31B istnieją już `weighted_torus_lap` i `weighted_torus_power`.
Tutaj każdemu łączu dodatniemu przypisujemy własny współczynnik.
Zachowujemy krotności przy okresach 1 i 2. Znak laplasjanu jest dodatni,
a energia łączy to połowa mocy, czyli ćwierć sumy po parach uporządkowanych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L3_R63Hodge

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L3_BondTransferAndWeightedLaplacian

section Graph
variable {V : Type*} [Fintype V]

/-- Forma R63 w konwencji `⟨f,LcW c g⟩`, bez czynnika 1/2. -/
def graphForm (c : V → V → ℝ) (f g : V → ℝ) : ℝ :=
  ∑ i, f i * LcW c g i

/-- Polaryzacja jest poprawna także dla wag skierowanych. -/
theorem graphForm_add (c : V → V → ℝ) (f g : V → ℝ) :
    graphForm c (f + g) (f + g) = graphForm c f f + graphForm c g g +
      graphForm c f g + graphForm c g f := by
  have hadd (i : V) : LcW c (f + g) i = LcW c f i + LcW c g i := by
    unfold LcW
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply]
    ring
  unfold graphForm
  simp only [hadd, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Sama forma kwadratowa wyznacza sumę wag obu orientacji poza przekątną.
W szczególności nie da się ukryć ujemnej wagi symetrycznej przez zmianę orientacji. -/
theorem pair_weight_of_quadratic {c d : V → V → ℝ}
    (h : ∀ f, graphForm c f f = graphForm d f f) {i j : V} (hij : i ≠ j) :
    c i j + c j i = d i j + d j i := by
  classical
  let e (v u : V) : ℝ := if u = v then 1 else 0
  have cross (w : V → V → ℝ) (u v : V) (hne : u ≠ v) :
      graphForm w (e u) (e v) = -w u v := by
    simp [graphForm, e, ite_mul, LcW, hne, mul_ite, mul_neg]
  have hp := h (e i + e j)
  rw [graphForm_add, graphForm_add, h (e i), h (e j),
    cross c i j hij, cross c j i hij.symm, cross d i j hij, cross d j i hij.symm] at hp
  linarith

end Graph

section Links
variable {n : Fin 3 → ℕ}

/-- Energia łączy z rzeczywistym polem współczynników, w normalizacji L5. -/
def weightedLinkEnergy (w E : LinkArray n) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ x, w a x * E a x ^ 2

/-- Iloczyn pól łączy w tym wzorze jest punktowy. -/
theorem weightedLinkEnergy_dot (w E : LinkArray n) :
    weightedLinkEnergy w E = dotLinks E (w * E) / 2 := by
  unfold weightedLinkEnergy dotLinks
  rw [one_div, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.mul_apply]
  ring

/-- Waga jednostkowa przywraca dokładnie `linkEnergy` z L3. -/
theorem weightedLinkEnergy_one (E : LinkArray n) :
    weightedLinkEnergy 1 E = linkEnergy E := by
  rw [weightedLinkEnergy_dot, one_mul]
  rfl

/-- Nieujemność energii przy nieujemnych wagach na łączach. -/
theorem weightedLinkEnergy_nonneg {w : LinkArray n} (hw : ∀ a x, 0 ≤ w a x)
    (E : LinkArray n) : 0 ≤ weightedLinkEnergy w E :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (hw a x) (sq_nonneg _))

/-- Przy dodatnich wagach zerowa energia wymusza zerowe pole na każdym łączu. -/
theorem weightedLinkEnergy_zero_iff {w : LinkArray n} (hw : ∀ a x, 0 < w a x)
    (E : LinkArray n) : weightedLinkEnergy w E = 0 ↔ E = 0 := by
  constructor
  · intro h
    have hz := (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hnn (a : Fin 3) (x : Sites n) : 0 ≤ w a x * E a x ^ 2 :=
      mul_nonneg (hw a x).le (sq_nonneg _)
    funext a x
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      Finset.sum_nonneg fun y _ => hnn b y)).mp hz a (Finset.mem_univ _)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn a y)).mp ha x (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (hw a x).ne')
  · rintro rfl
    simp [weightedLinkEnergy]

end Links

section Torus
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Waga pary węzłów jest sumą przewodności wszystkich łączy między nimi.
Wyrażenie obejmuje też obie orientacje krótkich okresów. -/
def siteWeights (w : LinkArray n) (x y : Sites n) : ℝ :=
  ∑ a, ((if after a x = y then w a x else 0) +
        (if after a y = x then w a y else 0))

/-- Symetria nie wymaga stałości ani zgodności wag na sąsiednich łączach. -/
theorem siteWeights_symmetric (w : LinkArray n) (x y : Sites n) :
    siteWeights w x y = siteWeights w y x :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

/-- Przewodności nieujemne dają graf o wagach nieujemnych. -/
theorem siteWeights_nonneg {w : LinkArray n} (hw : ∀ a x, 0 ≤ w a x)
    (x y : Sites n) : 0 ≤ siteWeights w x y := by
  apply Finset.sum_nonneg
  intro a _
  exact add_nonneg (ite_nonneg (hw a x) le_rfl) (ite_nonneg (hw a y) le_rfl)

/-- Każde istniejące łącze o dodatniej przewodności daje dodatnią wagę pary. -/
theorem siteWeights_pos_on_link {w : LinkArray n} (hw : ∀ a x, 0 ≤ w a x)
    (a : Fin 3) (x : Sites n) (ha : 0 < w a x) : 0 < siteWeights w x (after a x) := by
  refine Finset.sum_pos' (fun b _ => add_nonneg (ite_nonneg (hw b x) le_rfl)
    (ite_nonneg (hw b (after a x)) le_rfl)) ⟨a, Finset.mem_univ _, ?_⟩
  rw [ite_eq_left rfl]
  exact add_pos_of_pos_of_nonneg ha (ite_nonneg (hw a _) le_rfl)

/-- Dla jedynek otrzymujemy istniejący graf R63, łącznie z przekątną. -/
theorem siteWeights_one (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    siteWeights (1 : LinkArray n) = torusWeights n := by
  funext x y
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : after a y = x ↔ before a x = y :=
    (translation (n := n) a).eq_symm_apply.symm.trans eq_comm
  simp only [h, Pi.one_apply]

/-- Tożsamość operatorów dla dowolnych zmiennych współczynników rzeczywistych.
Waga wsteczna jest pobierana u początku łącza wstecznego. -/
theorem LcW_siteWeights (w : LinkArray n) (p : ScalarField n) :
    LcW (siteWeights w) p = divergence (w * electro p) := by
  funext x
  unfold LcW siteWeights divergence
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (y : Sites n) : after a y = x ↔ before a x = y :=
    (translation (n := n) a).eq_symm_apply.symm.trans eq_comm
  have hinv : after a (before a x) = x := (translation (n := n) a).apply_symm_apply x
  simp only [h, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq,
    diff, Pi.mul_apply, electro, hinv]
  ring

/-- Specjalizacja do laplasjanu Hodge'a z kontrolą konwencji znaku. -/
theorem LcW_one_eq_lap (p : ScalarField n) :
    LcW (siteWeights 1) p = lap p := by
  rw [siteWeights_one, weighted_torus_lap]

/-- Forma dwuliniowa R63 to dokładnie ważony iloczyn pól elektrostatycznych. -/
theorem graphForm_siteWeights (w : LinkArray n) (p q : ScalarField n) :
    graphForm (siteWeights w) p q = dotLinks (electro p) (w * electro q) := by
  unfold graphForm
  rw [LcW_siteWeights, integration_by_parts]

/-- Odpowiednik wzoru na energię na torusie dla rzeczywistego pola przewodności. -/
theorem weightedLinkEnergy_electro (w : LinkArray n) (p : ScalarField n) :
    weightedLinkEnergy w (electro p) = graphForm (siteWeights w) p p / 2 := by
  rw [weightedLinkEnergy_dot, graphForm_siteWeights]

/-- Postać różnicowa ważonej energii, z obiema orientacjami pary. -/
theorem weightedLinkEnergy_pairs (w : LinkArray n) (p : ScalarField n) :
    (∑ x, ∑ y, siteWeights w x y * (p x - p y) ^ 2) =
      4 * weightedLinkEnergy w (electro p) := by
  rw [← energia_LcW _ (siteWeights_symmetric w), weightedLinkEnergy_electro]
  unfold graphForm
  ring

/-- Jawne połączenie z energią `linkEnergy` bez utożsamiania jej z `linkPower`. -/
theorem linkEnergy_pairs (p : ScalarField n) :
    (∑ x, ∑ y, torusWeights n x y * (p x - p y) ^ 2) = 4 * linkEnergy (electro p) := by
  rw [← siteWeights_one, weightedLinkEnergy_pairs, weightedLinkEnergy_one]

/-- Na dodatnich przewodnościach jądro skalarne składa się dokładnie ze stałych. -/
theorem LcW_siteWeights_kernel {w : LinkArray n} (hw : ∀ a x, 0 < w a x)
    (p : ScalarField n) : LcW (siteWeights w) p = 0 ↔ ∀ x, p x = p 0 := by
  constructor
  · intro h
    apply no_slope p
    rw [← weightedLinkEnergy_zero_iff hw, weightedLinkEnergy_electro]
    simp [graphForm, h]
  · intro h
    funext x
    exact Finset.sum_eq_zero fun y _ => by rw [h x, h y, sub_self, mul_zero]

end Torus

section Poisson
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Laplasjan R63 przypięty przez dodanie sumy potencjału, jak w L3. -/
def pinnedWeighted (w : LinkArray n) : ScalarField n →ₗ[ℝ] ScalarField n where
  toFun p x := LcW (siteWeights w) p x + ∑ y, p y
  map_add' p q := by
    funext x
    simp only [LcW, Pi.add_apply, Finset.sum_add_distrib]
    have h (y : Sites n) : siteWeights w x y * (p x + q x - (p y + q y)) =
        siteWeights w x y * (p x - p y) + siteWeights w x y * (q x - q y) := by ring
    simp only [h, Finset.sum_add_distrib]
    ring
  map_smul' t p := by
    funext x
    simp only [LcW, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Neutralne źródło usuwa człon przypinający, także dla zmiennych wag. -/
theorem unpinWeighted (w : LinkArray n) (p f : ScalarField n)
    (h : pinnedWeighted w p = f) (hf : ∑ x, f x = 0) :
    (∑ x, p x) = 0 ∧ LcW (siteWeights w) p = f := by
  subst f
  change (∑ x, (LcW (siteWeights w) p x + ∑ y, p y)) = 0 at hf
  rw [LcW_siteWeights, Finset.sum_add_distrib, divergence_sum, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  have hc : (Fintype.card (Sites n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs := (mul_eq_zero.mp hf).resolve_left hc
  refine ⟨hs, ?_⟩
  funext x
  change LcW (siteWeights w) p x = LcW (siteWeights w) p x + ∑ y, p y
  rw [hs, add_zero]

/-- Dodatnie przewodności gwarantują odwracalność operatora przypiętego. -/
theorem pinnedWeighted_injective {w : LinkArray n} (hw : ∀ a x, 0 < w a x) :
    Function.Injective (pinnedWeighted w) := by
  intro p q h
  obtain ⟨hs, hl⟩ := unpinWeighted w (p - q) 0 (by rw [map_sub, h, sub_self]) (by simp)
  have hk := (LcW_siteWeights_kernel hw _).mp hl
  rw [Finset.sum_congr rfl (fun x _ => hk x), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  have hc : (Fintype.card (Sites n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply sub_eq_zero.mp
  funext x
  exact (hk x).trans ((mul_eq_zero.mp hs).resolve_left hc)

/-- Poisson R63 dla dowolnych dodatnich przewodności. Warunkiem jest dokładnie neutralność. -/
theorem weighted_poisson_iff {w : LinkArray n} (hw : ∀ a x, 0 < w a x)
    (f : ScalarField n) :
    (∃! p : ScalarField n, (∑ x, p x) = 0 ∧ LcW (siteWeights w) p = f) ↔
      (∑ x, f x) = 0 := by
  constructor
  · rintro ⟨p, ⟨_, rfl⟩, _⟩
    rw [LcW_siteWeights, divergence_sum]
  · intro hf
    obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective (pinnedWeighted_injective hw) f
    refine ⟨p, unpinWeighted w p f hp hf, ?_⟩
    rintro q ⟨hs, hl⟩
    apply pinnedWeighted_injective hw
    rw [hp]
    funext x
    change LcW (siteWeights w) q x + ∑ y, q y = f x
    rw [hs, hl, add_zero]

/-- Dokładny rozkład energii przy zgodności ważonej dywergencji.
Do tożsamości wystarcza równanie pola, bez warunku znaku. -/
theorem weighted_energy_split (w E : LinkArray n) (p : ScalarField n)
    (h : LcW (siteWeights w) p = divergence (w * E)) :
    divergence (w * (E - electro p)) = 0 ∧
    dotLinks (electro p) (w * (E - electro p)) = 0 ∧
    weightedLinkEnergy w E = graphForm (siteWeights w) p p / 2 +
      weightedLinkEnergy w (E - electro p) := by
  rw [LcW_siteWeights] at h
  have hz : divergence (w * (E - electro p)) = 0 := by
    rw [mul_sub]
    funext x
    have hsub : divergence (w * E - w * electro p) x =
        divergence (w * E) x - divergence (w * electro p) x := by
      unfold divergence diff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [hsub, h, sub_self]
    rfl
  have ho : dotLinks (electro p) (w * (E - electro p)) = 0 := by
    rw [integration_by_parts, hz]
    simp
  refine ⟨hz, ho, ?_⟩
  rw [← weightedLinkEnergy_electro]
  have hid : weightedLinkEnergy w E = weightedLinkEnergy w (electro p) +
      weightedLinkEnergy w (E - electro p) + dotLinks (electro p) (w * (E - electro p)) := by
    unfold weightedLinkEnergy dotLinks
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  simpa only [ho, add_zero] using hid

/-- Jedyny potencjał o sumie zerowej oddziela składową podłużną od pola
spełniającego ważone prawo Gaussa. -/
theorem weighted_hodge_decompose {w : LinkArray n} (hw : ∀ a x, 0 < w a x)
    (E : LinkArray n) :
    ∃! p : ScalarField n, (∑ x, p x) = 0 ∧ LcW (siteWeights w) p = divergence (w * E) ∧
      divergence (w * (E - electro p)) = 0 ∧
      dotLinks (electro p) (w * (E - electro p)) = 0 ∧
      weightedLinkEnergy w E = graphForm (siteWeights w) p p / 2 +
        weightedLinkEnergy w (E - electro p) := by
  obtain ⟨p, ⟨hs, hp⟩, hu⟩ := (weighted_poisson_iff hw _).mpr (divergence_sum (w * E))
  exact ⟨p, ⟨hs, hp, weighted_energy_split w E p hp⟩, fun q hq => hu q ⟨hq.1, hq.2.1⟩⟩

/-- Minimum energii dla zadanego ładunku jest osiągane dokładnie na polu podłużnym. -/
theorem weighted_energy_minimum {w : LinkArray n} (hw : ∀ a x, 0 < w a x)
    (p : ScalarField n) (E : LinkArray n)
    (h : LcW (siteWeights w) p = divergence (w * E)) :
    weightedLinkEnergy w (electro p) ≤ weightedLinkEnergy w E ∧
    (weightedLinkEnergy w (electro p) = weightedLinkEnergy w E ↔ E = electro p) := by
  have hs := (weighted_energy_split w E p h).2.2
  rw [← weightedLinkEnergy_electro] at hs
  rw [hs]
  exact ⟨le_add_of_nonneg_right (weightedLinkEnergy_nonneg (fun a x => (hw a x).le) _),
    by rw [eq_comm, add_eq_left, weightedLinkEnergy_zero_iff hw, sub_eq_zero]⟩

end Poisson

/-! ## Audyt zależności -/

#print axioms graphForm
#print axioms graphForm_add
#print axioms pair_weight_of_quadratic
#print axioms weightedLinkEnergy
#print axioms weightedLinkEnergy_dot
#print axioms weightedLinkEnergy_one
#print axioms weightedLinkEnergy_nonneg
#print axioms weightedLinkEnergy_zero_iff
#print axioms siteWeights
#print axioms siteWeights_symmetric
#print axioms siteWeights_nonneg
#print axioms siteWeights_pos_on_link
#print axioms siteWeights_one
#print axioms LcW_siteWeights
#print axioms LcW_one_eq_lap
#print axioms graphForm_siteWeights
#print axioms weightedLinkEnergy_electro
#print axioms weightedLinkEnergy_pairs
#print axioms linkEnergy_pairs
#print axioms LcW_siteWeights_kernel
#print axioms pinnedWeighted
#print axioms unpinWeighted
#print axioms pinnedWeighted_injective
#print axioms weighted_poisson_iff
#print axioms weighted_energy_split
#print axioms weighted_hodge_decompose
#print axioms weighted_energy_minimum

end SeedCore.L3_R63Hodge
