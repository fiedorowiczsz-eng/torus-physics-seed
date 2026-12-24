import SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# SeedCore.L3_LatticeHodge — Kanoniczna analiza wektorowa, Poisson i rozkład Hodge'a na `Sites n`

Wszystkie operatory działają na tym samym torusie `Sites n` o dodatnich wymiarach.
Rozwiązalność i minimalizacja dotyczą dowolnego neutralnego źródła. Zastosowanie
do gęstości spinora Diraca znajduje się w `L4_DiracWilsonWellPosed`.

1. `integration_by_parts`: `dotLinks (electro p) E = ∑ x, p x * divergence E x`.
2. `no_slope` i `lap_kernel`: jądro gradientu i laplasjanu to wyłącznie funkcje stałe.
3. `poisson_iff`: dokładny warunek rozwiązalności dyskretnego równania Poissona
   `(∃! p, ∑ x, p x = 0 ∧ lap p = f) ↔ ∑ x, f x = 0`.
4. `unique_minimum_energy_field`: każde neutralne źródło wyznacza jednoznaczne pole
   o minimalnej energii elektrycznej `E = electro p`.
5. `curl_lap_identity` i `hodge_decompose`: dokładny dyskretny rozkład Hodge'a każdego pola łączy `A`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace SeedCore.L3_LatticeHodge

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open scoped BigOperators

section Torus
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

abbrev ScalarField (n : Fin 3 → ℕ) : Type := Sites n → ℝ

def gradient (p : ScalarField n) : LinkArray n :=
  fun a x => p (after a x) - p x

def electro (p : ScalarField n) : LinkArray n :=
  fun a x => -(p (after a x) - p x)

def lap (p : ScalarField n) : ScalarField n :=
  divergence (electro p)

def dotLinks (F G : LinkArray n) : ℝ :=
  ∑ a : Fin 3, ∑ x : Sites n, F a x * G a x

def linkPower (F : LinkArray n) : ℝ :=
  dotLinks F F

def linkEnergy (F : LinkArray n) : ℝ :=
  linkPower F / 2

omit [∀ a, NeZero (n a)] in
theorem linkPower_nonneg (F : LinkArray n) : 0 ≤ linkPower F := by
  unfold linkPower dotLinks
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

omit [∀ a, NeZero (n a)] in
theorem linkPower_eq_zero_iff (F : LinkArray n) : linkPower F = 0 ↔ F = 0 := by
  constructor
  · intro h
    unfold linkPower dotLinks at h
    funext a x
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      Finset.sum_nonneg fun y _ => mul_self_nonneg (F b y))).mp h a (Finset.mem_univ a)
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      mul_self_nonneg (F a y))).mp ha x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hx
  · rintro rfl
    simp [linkPower, dotLinks]

/-- Całkowanie przez części na kanonicznym torusie `Sites n`. -/
theorem integration_by_parts (p : ScalarField n) (E : LinkArray n) :
    dotLinks (electro p) E = ∑ x : Sites n, p x * divergence E x := by
  have hAxis (a : Fin 3) :
      (∑ x : Sites n, electro p a x * E a x) = ∑ x : Sites n, p x * diff a (E a) x := by
    have h1 : (∑ x : Sites n, electro p a x * E a x) =
        (∑ x : Sites n, p x * E a x) - (∑ x : Sites n, p (after a x) * E a x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by unfold electro; ring
    have h2 : (∑ x : Sites n, p (after a x) * E a x) =
        ∑ x : Sites n, p x * E a (before a x) := by
      rw [← Equiv.sum_comp (translation (n := n) a).symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change p (after a (before a x)) * E a (before a x) = _
      rw [show after a (before a x) = x from (translation (n := n) a).apply_symm_apply x]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by unfold diff; ring
  unfold dotLinks
  simp_rw [hAxis]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold divergence
  rw [Finset.mul_sum]

theorem lap_reciprocity (p r : ScalarField n) :
    (∑ x : Sites n, p x * lap r x) = ∑ x : Sites n, r x * lap p x := by
  unfold lap
  rw [← integration_by_parts, ← integration_by_parts]
  unfold dotLinks
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

open Fin.NatCast in
theorem no_slope (p : ScalarField n) (h : electro p = 0) (x : Sites n) :
    p x = p 0 := by
  have hStep (a : Fin 3) (y : Sites n) : p (after a y) = p y := by
    have e := congrFun (congrFun h a) y
    change -(p (after a y) - p y) = 0 at e
    linarith
  have hLine (a : Fin 3) (y : Sites n) (k : ℕ) :
      p (Function.update y a (k : Fin (n a))) = p (Function.update y a 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hupd : after a (Function.update y a (k : Fin (n a))) =
          Function.update y a (((k + 1 : ℕ) : Fin (n a))) := by
        unfold after
        simp only [Function.update_self, Function.update_idem, Nat.cast_add, Nat.cast_one]
      rw [← hupd, hStep, ih]
  have hReset (a : Fin 3) (y : Sites n) : p y = p (Function.update y a 0) := by
    have hcast : ((y a).val : Fin (n a)) = y a := Fin.cast_val_eq_self (y a)
    have h := hLine a y (y a).val
    rw [hcast, Function.update_eq_self] at h
    exact h
  have hZero : Function.update (Function.update (Function.update x 0 0) 1 0) 2 0 = 0 := by
    funext a
    fin_cases a <;> simp [Function.update]
  exact (hReset 0 x).trans ((hReset 1 _).trans ((hReset 2 _).trans (congrArg p hZero)))

theorem lap_kernel (p : ScalarField n) (h : lap p = 0) (x : Sites n) : p x = p 0 := by
  have hpow : linkPower (electro p) = 0 := by
    unfold linkPower
    rw [integration_by_parts]
    change ∑ y : Sites n, p y * lap p y = 0
    rw [h]
    simp
  exact no_slope p ((linkPower_eq_zero_iff _).mp hpow) x

/-- Liniowy operator Poissona z przypiętą średnią `p ↦ lap p + ∑ y, p y`. -/
def pinnedLap (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : ScalarField n →ₗ[ℝ] ScalarField n where
  toFun p x := lap p x + ∑ y : Sites n, p y
  map_add' p r := by
    funext x
    have hl : lap (p + r) x = lap p x + lap r x := by
      simp only [lap, divergence, diff, electro, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [Pi.add_apply, hl, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, lap, divergence, diff, electro,
      ← Finset.mul_sum]
    have hlin : (∑ a : Fin 3, (-(c * p (after a x) - c * p x) -
        -(c * p (after a (before a x)) - c * p (before a x)))) =
        c * ∑ a : Fin 3, (-(p (after a x) - p x) -
          -(p (after a (before a x)) - p (before a x))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hlin]
    ring

theorem unpin_lap (p f : ScalarField n) (h : pinnedLap n p = f) (hf : ∑ x : Sites n, f x = 0) :
    (∑ x : Sites n, p x) = 0 ∧ lap p = f := by
  have hc : (Fintype.card (Sites n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : (∑ x : Sites n, p x) = 0 := by
    rw [← h] at hf
    change (∑ x : Sites n, (lap p x + ∑ y : Sites n, p y)) = 0 at hf
    rw [Finset.sum_add_distrib, show (∑ x : Sites n, lap p x) = 0 from divergence_sum _,
        zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_left hc
  refine ⟨hs, ?_⟩
  rw [← h]
  funext x
  change lap p x = lap p x + ∑ y : Sites n, p y
  rw [hs, add_zero]

theorem pinnedLap_injective (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] :
    Function.Injective (pinnedLap n) := by
  intro p r h
  obtain ⟨hs, hl⟩ := unpin_lap (p - r) 0 (by rw [map_sub, h, sub_self]) (by simp)
  have hk := lap_kernel (p - r) hl
  have hh : (∑ x : Sites n, (p - r) x) = (Fintype.card (Sites n) : ℝ) * ((p - r) 0) := by
    rw [Finset.sum_congr rfl (fun x _ => hk x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Sites n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : (p - r) 0 = 0 := (mul_eq_zero.mp (hh.symm.trans hs)).resolve_left hc
  apply sub_eq_zero.mp
  funext x
  exact (hk x).trans hz

/-- **Prawo Poissona na kanonicznym torusie `Sites n`:**
równanie `lap p = f` ze średnią zerową ma jedyne rozwiązanie wtedy i tylko wtedy, gdy `∑ f = 0`. -/
theorem poisson_iff (f : ScalarField n) :
    (∃! p : ScalarField n, (∑ x : Sites n, p x) = 0 ∧ lap p = f) ↔ (∑ x : Sites n, f x) = 0 := by
  constructor
  · rintro ⟨p, ⟨_, rfl⟩, _⟩
    exact divergence_sum _
  · intro hf
    obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective (pinnedLap_injective n) f
    refine ⟨p, unpin_lap p f hp hf, ?_⟩
    rintro r ⟨hs, hl⟩
    apply pinnedLap_injective n
    rw [hp]
    funext x
    change lap r x + ∑ y : Sites n, r y = f x
    rw [hs, hl, add_zero]

theorem energy_orthogonal_split (p : ScalarField n) (E : LinkArray n)
    (hdiv : divergence E = lap p) :
    linkEnergy E = linkEnergy (electro p) + linkEnergy (E - electro p) := by
  have hdivSub : divergence (E - electro p) = 0 := by
    funext x
    have hsub : divergence (E - electro p) x = divergence E x - divergence (electro p) x := by
      unfold divergence diff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
    rw [hsub, hdiv]
    exact sub_self _
  have horth : dotLinks (electro p) (E - electro p) = 0 := by
    rw [integration_by_parts, hdivSub]
    simp
  have hpow : linkPower E = linkPower (electro p) + linkPower (E - electro p) +
      2 * dotLinks (electro p) (E - electro p) := by
    unfold linkPower dotLinks
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; ring
  unfold linkEnergy
  rw [hpow, horth]
  ring

/-- Każde neutralne źródło wyznacza jednoznaczne pole o minimalnej energii elektrycznej. -/
theorem unique_minimum_energy_field (f : ScalarField n) (hf : ∑ x : Sites n, f x = 0) :
    ∃! F : LinkArray n, divergence F = f ∧ ∀ E : LinkArray n, divergence E = f → linkEnergy F ≤ linkEnergy E := by
  obtain ⟨p, ⟨_, hp⟩, _⟩ := (poisson_iff f).mpr hf
  refine ⟨electro p, ⟨hp, ?_⟩, ?_⟩
  · intro E hE
    have hsplit := energy_orthogonal_split p E (hE.trans hp.symm)
    have hnn : 0 ≤ linkEnergy (E - electro p) :=
      div_nonneg (linkPower_nonneg _) (by norm_num)
    linarith
  · rintro E ⟨hE, hmin⟩
    have hsplit := energy_orthogonal_split p E (hE.trans hp.symm)
    have hle := hmin (electro p) hp
    have hnn : 0 ≤ linkEnergy (E - electro p) :=
      div_nonneg (linkPower_nonneg _) (by norm_num)
    have hz : linkPower (E - electro p) = 0 := by
      unfold linkEnergy at hsplit hle hnn
      linarith
    exact sub_eq_zero.mp ((linkPower_eq_zero_iff _).mp hz)

/-! ### 2. Dyskretny rozkład Hodge'a na `Sites n` -/

theorem after_before_comm (a b : Fin 3) (x : Sites n) :
    after a (before b x) = before b (after a x) := by
  by_cases h : a = b
  · subst b
    exact ((translation (n := n) a).apply_symm_apply x).trans
      ((translation (n := n) a).symm_apply_apply x).symm
  · unfold after before
    rw [Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
        Function.update_comm (Ne.symm h)]

theorem after_comm (a b : Fin 3) (x : Sites n) :
    after a (after b x) = after b (after a x) := by
  by_cases h : a = b
  · subst h; rfl
  · unfold after
    rw [Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
        Function.update_comm (Ne.symm h)]

theorem curl_lap_identity (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    magnetic A a x = lap (A a) x - electro (divergence A) a x := by
  have hRow (b : Fin 3) :
      diff b (flux A a b) x =
        diff b (electro (A a) b) x + diff b (A b) (after a x) - diff b (A b) x := by
    unfold diff flux electro
    rw [after_before_comm a b]
    ring
  unfold magnetic coDiv lap
  simp_rw [hRow]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold divergence electro
  ring

theorem magnetic_electro_zero (p : ScalarField n) : magnetic (electro p) = 0 := by
  have hfl (a b : Fin 3) (x : Sites n) : flux (electro p) a b x = 0 := by
    unfold flux electro
    rw [after_comm a b]
    ring
  funext a x
  unfold magnetic coDiv diff
  simp [hfl]

/-- **Dyskretny rozkład Hodge'a na `Sites n`:**
każde pole łączy `A` rozkłada się ortogonalnie na część podłużną `electro p` i bezdywergencyjną
część poprzeczną `A - electro p` o niezmienionym polu magnetycznym `magnetic`. -/
theorem hodge_decompose (A : LinkArray n) :
    ∃ p : ScalarField n,
      (∑ x : Sites n, p x) = 0 ∧
      lap p = divergence A ∧
      divergence (A - electro p) = 0 ∧
      magnetic (A - electro p) = magnetic A ∧
      dotLinks (electro p) (A - electro p) = 0 ∧
      linkEnergy A = linkEnergy (electro p) + linkEnergy (A - electro p) := by
  obtain ⟨p, ⟨hs, hp⟩, _⟩ := (poisson_iff (divergence A)).mpr (divergence_sum A)
  have hdiv : divergence (A - electro p) = 0 := by
    funext x
    have hsub : divergence (A - electro p) x = divergence A x - divergence (electro p) x := by
      unfold divergence diff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
    rw [hsub]
    change divergence A x - lap p x = 0
    rw [hp, sub_self]
  have hmag : magnetic (A - electro p) = magnetic A := by
    funext a x
    have hfl (b : Fin 3) (y : Sites n) : flux (A - electro p) a b y = flux A a b y := by
      unfold flux electro
      simp only [Pi.sub_apply]
      rw [after_comm a b]
      ring
    unfold magnetic coDiv diff
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hfl, hfl]
  have horth : dotLinks (electro p) (A - electro p) = 0 := by
    rw [integration_by_parts, hdiv]
    simp
  exact ⟨p, hs, hp, hdiv, hmag, horth, energy_orthogonal_split p A hp.symm⟩

end Torus

#print axioms integration_by_parts
#print axioms no_slope
#print axioms poisson_iff
#print axioms unique_minimum_energy_field
#print axioms curl_lap_identity
#print axioms hodge_decompose

end SeedCore.L3_LatticeHodge
