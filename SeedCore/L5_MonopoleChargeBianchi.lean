import SeedCore.L5_DiracMaxwellPhysics
import SeedCore.L5_BlochHiggsJackiwRebbi
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# SeedCore.L5_MonopoleChargeBianchi — Dyskretny ładunek magnetyczny DeGranda–Toussainta z tożsamości Bianchiego i port `SeedCharge`

Fala 12, Moduł 1 (Etap 2 planu ataku) — łączy dwa niezależne elementy w jednym, czystym module `SeedCoreV2`:
1. **Ładunek monopola na dowolnym 3-torusie `Sites n` przez `flux_bianchi_zero` (`L5_DiracMaxwellPhysics`):**
   - `red θ := toIocMod two_pi_pos (-π) θ` (owinięcie strumienia plakietki do `(-π, π]`, konstrukcja DeGranda–Toussainta).
   - `dtDivB A x` = dywergencja przednia owiniętych strumieni plakietkowych przez 6 ścian komórki `x`.
   - **`latticeMonopoleCharge_isInt`**: dla DOWOLNEGO pola łączy `A : LinkArray n` i każdego `x : Sites n`
     istnieje `m : ℤ` takie, że `latticeMonopoleCharge A x = m` (wynika wprost z `flux_bianchi_zero`).
   - **`latticeMonopoleCharge_no_half`**: `latticeMonopoleCharge A x ≠ 1 / 2`.
   - **`sum_latticeMonopoleCharge_eq_zero`**: całkowity ładunek topologiczny na dowolnym okresowym
     3-torusie `Sites n` wynosi dokładnie `0` (dlatego para monopol+antymonopol leży w sektorze próżni `Q = 0`).
2. **Port `38_SeedCharge.lean` na kanoniczne `L0_Seed.SeedPair` i `L4_DiracMaxwellBridge.pairInner`:**
   - `charge_integer`, `no_half_charge`, `cube_faces_are_squares`, `unitCube_closed`,
     `cube_charge_isInt`, `cube_no_half_charge`, `cube_charge_hedgehog = 1`,
     `cube_charge_antiHedgehog = -1`, `exists_cube_charge_one`.
   - Zastrzeżenie audytowe (zgodne z protokołem 38): `cube_charge` dowodzi całkowitości owiniętej sumy
     faz krawędziowych na kostce oraz istnienia świadków `±1`; nie dowodzi formalnie równości ze stopniem
     odwzorowania wektora Blocha `n̂` w ogólnym przypadku.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_MonopoleChargeBianchi

open Real Finset
open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellPhysics
open scoped BigOperators

/-! ### 1. Redukcja fazy do `(-π, π]` i dyskretny ładunek monopola z `flux_bianchi_zero` na `Sites n` -/

/-- Redukcja kąta (strumienia plakietki) do przedziału `(-π, π]`. -/
def red (θ : ℝ) : ℝ := toIocMod two_pi_pos (-Real.pi) θ

lemma red_mem (θ : ℝ) : red θ ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
  toIocMod_mem_Ioc _ _ _

lemma sub_red (θ : ℝ) : θ - red θ = (toIocDiv two_pi_pos (-Real.pi) θ : ℝ) * (2 * Real.pi) := by
  unfold red
  rw [self_sub_toIocMod, zsmul_eq_mul]

lemma red_eq_sub_div (θ : ℝ) :
    red θ = θ - (toIocDiv two_pi_pos (-Real.pi) θ : ℝ) * (2 * Real.pi) := by
  linarith [sub_red θ]

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Dyskretna dywergencja przednia owiniętych strumieni plakietkowych (konstrukcja DeGranda–Toussainta)
na komórce dualnej przy węźle `x : Sites n`. -/
def dtDivB (A : LinkArray n) (x : Sites n) : ℝ :=
  (red (flux A 1 2 (after 0 x)) - red (flux A 1 2 x)) +
  (red (flux A 2 0 (after 1 x)) - red (flux A 2 0 x)) +
  (red (flux A 0 1 (after 2 x)) - red (flux A 0 1 x))

/-- Dyskretny ładunek magnetyczny (liczba monopoli) w komórce `x : Sites n`. -/
def latticeMonopoleCharge (A : LinkArray n) (x : Sites n) : ℝ :=
  dtDivB A x / (2 * Real.pi)

/-- **Kwantyzacja ładunku monopola z tożsamości Bianchiego (`flux_bianchi_zero`):**
dla DOWOLNEGO pola łączy `A : LinkArray n` i dowolnego węzła `x : Sites n`
`latticeMonopoleCharge A x` jest dokładnie liczbą całkowitą `m : ℤ`. -/
theorem latticeMonopoleCharge_isInt (A : LinkArray n) (x : Sites n) :
    ∃ m : ℤ, latticeMonopoleCharge A x = m := by
  let k0p := toIocDiv two_pi_pos (-Real.pi) (flux A 1 2 (after 0 x))
  let k0m := toIocDiv two_pi_pos (-Real.pi) (flux A 1 2 x)
  let k1p := toIocDiv two_pi_pos (-Real.pi) (flux A 2 0 (after 1 x))
  let k1m := toIocDiv two_pi_pos (-Real.pi) (flux A 2 0 x)
  let k2p := toIocDiv two_pi_pos (-Real.pi) (flux A 0 1 (after 2 x))
  let k2m := toIocDiv two_pi_pos (-Real.pi) (flux A 0 1 x)
  refine ⟨-((k0p - k0m) + (k1p - k1m) + (k2p - k2m)), ?_⟩
  have hB := flux_bianchi_zero A x
  have hdt : dtDivB A x =
      (-((k0p - k0m) + (k1p - k1m) + (k2p - k2m)) : ℤ) * (2 * Real.pi) := by
    unfold dtDivB
    rw [red_eq_sub_div (flux A 1 2 (after 0 x)), red_eq_sub_div (flux A 1 2 x),
        red_eq_sub_div (flux A 2 0 (after 1 x)), red_eq_sub_div (flux A 2 0 x),
        red_eq_sub_div (flux A 0 1 (after 2 x)), red_eq_sub_div (flux A 0 1 x)]
    push_cast
    linear_combination hB
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  unfold latticeMonopoleCharge
  rw [hdt]
  exact mul_div_cancel_right₀ _ hpi

/-- **Zakaz ładunku połówkowego na dowolnej komórce 3-torusa `Sites n`.** -/
theorem latticeMonopoleCharge_no_half (A : LinkArray n) (x : Sites n) :
    latticeMonopoleCharge A x ≠ 1 / 2 := by
  obtain ⟨m, hm⟩ := latticeMonopoleCharge_isInt A x
  rw [hm]
  intro h
  have h2 : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- **Całkowity ładunek topologiczny monopoli na okresowym 3-torusie `Sites n` zawsze wynosi `0`:**
każde przesunięcie `after a` jest bijekcją na `Sites n`, więc dywergencja teleskopuje się do zera. -/
theorem sum_latticeMonopoleCharge_eq_zero (A : LinkArray n) :
    (∑ x : Sites n, latticeMonopoleCharge A x) = 0 := by
  have hAxis (a b c : Fin 3) :
      (∑ x : Sites n, (red (flux A b c (after a x)) - red (flux A b c x))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hsh : (∑ x : Sites n, red (flux A b c (after a x))) =
        ∑ x : Sites n, red (flux A b c x) :=
      Equiv.sum_comp (translation (n := n) a) (fun y => red (flux A b c y))
    rw [hsh, sub_self]
  have hSum : (∑ x : Sites n, dtDivB A x) = 0 := by
    unfold dtDivB
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hAxis 0 1 2, hAxis 1 2 0, hAxis 2 0 1]
    ring
  unfold latticeMonopoleCharge
  rw [← Finset.sum_div, hSum, zero_div]

end Lattice

/-! ### 2. Port `38_SeedCharge.lean` do `SeedCore` (zamknięty 2-kompleks + świadki `±1` na `SeedPair`) -/

section ClosedComplex
variable {P L : Type*} [Fintype P] [Fintype L]

/-- Zorientowana suma faz krawędziowych wokół ściany `p`. -/
def facePhase (o : P → L → ℤ) (θ : L → ℝ) (p : P) : ℝ := ∑ l, (o p l : ℝ) * θ l

lemma sum_facePhase_closed (o : P → L → ℤ) (closed : ∀ l, ∑ p, o p l = 0) (θ : L → ℝ) :
    ∑ p, facePhase o θ p = 0 := by
  unfold facePhase
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  rw [← Finset.sum_mul]
  have h : (∑ p, (o p l : ℝ)) = 0 := by exact_mod_cast closed l
  rw [h, zero_mul]

theorem charge_integer (o : P → L → ℤ) (closed : ∀ l, ∑ p, o p l = 0) (θ : L → ℝ) :
    ∃ m : ℤ, ∑ p, red (facePhase o θ p) = m * (2 * Real.pi) := by
  refine ⟨-∑ p, toIocDiv two_pi_pos (-Real.pi) (facePhase o θ p), ?_⟩
  have h := sum_facePhase_closed o closed θ
  have hp : ∀ p, red (facePhase o θ p) =
      facePhase o θ p - (toIocDiv two_pi_pos (-Real.pi) (facePhase o θ p) : ℝ) * (2 * Real.pi) :=
    fun p => red_eq_sub_div (facePhase o θ p)
  simp_rw [hp, Finset.sum_sub_distrib, h, ← Finset.sum_mul]
  push_cast
  ring

theorem no_half_charge (o : P → L → ℤ) (closed : ∀ l, ∑ p, o p l = 0) (θ : L → ℝ) :
    ∑ p, red (facePhase o θ p) ≠ (1 / 2 : ℝ) * (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := charge_integer o closed θ
  rw [hm]
  intro h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : (m : ℝ) = 1 / 2 := mul_right_cancel₀ hpi h
  have h2 : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast h2
  omega

end ClosedComplex

/-- Macierz incydencji 6 zorientowanych na zewnątrz ścian kostki jednostkowej z jej 12 krawędziami. -/
def cubeIncidence (p : Fin 3 × Fin 2) (l : Fin 3 × Fin 2 × Fin 2) : ℤ :=
  let d := p.1
  let s := p.2
  let i := d + 1
  let j := d + 2
  let σ : ℤ := if s = 1 then 1 else -1
  let k := l.1
  let a := l.2.1
  let b := l.2.2
  σ * ((if k = i ∧ a = 0 ∧ b = s then 1 else 0) + (if k = j ∧ a = s ∧ b = 1 then 1 else 0)
       - (if k = i ∧ a = 1 ∧ b = s then 1 else 0) - (if k = j ∧ a = s ∧ b = 0 then 1 else 0))

theorem cube_faces_are_squares : ∀ p, (∑ l, |cubeIncidence p l|) = 4 := by decide

theorem unitCube_closed : ∀ l, ∑ p, cubeIncidence p l = 0 := by decide

def edgeVertex (l : Fin 3 × Fin 2 × Fin 2) (t : Fin 2) : Fin 3 → Fin 2 :=
  fun c => if c = l.1 then t else if c = l.1 + 1 then l.2.1 else l.2.2

/-- Faza krawędziowa Ziarna (koneksja Berry'ego/Hopfa): `θ(x→y) = arg ⟨u_x, u_y⟩` na kanonicznym `SeedPair`. -/
def seedEdgePhase (u : (Fin 3 → Fin 2) → SeedPair) (l : Fin 3 × Fin 2 × Fin 2) : ℝ :=
  Complex.arg (pairInner (u (edgeVertex l 0)) (u (edgeVertex l 1)))

/-- Ładunek monopola kostki dla konfiguracji par Ziarna `u : (Fin 3 → Fin 2) → SeedPair`. -/
def cubeCharge (u : (Fin 3 → Fin 2) → SeedPair) : ℝ :=
  (∑ p, red (facePhase cubeIncidence (seedEdgePhase u) p)) / (2 * Real.pi)

theorem cubeCharge_isInt (u : (Fin 3 → Fin 2) → SeedPair) : ∃ m : ℤ, cubeCharge u = m := by
  obtain ⟨m, hm⟩ := charge_integer cubeIncidence unitCube_closed (seedEdgePhase u)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact ⟨m, by unfold cubeCharge; rw [hm]; exact mul_div_cancel_right₀ _ hpi⟩

theorem cubeCharge_no_half (u : (Fin 3 → Fin 2) → SeedPair) : cubeCharge u ≠ 1 / 2 := by
  obtain ⟨m, hm⟩ := cubeCharge_isInt u
  rw [hm]
  intro h
  have h2 : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Jawny świadek o ładunku `+1` na 8 wierzchołkach kostki jednostkowej. -/
def seedHedgehog (c : Fin 3 → Fin 2) : SeedPair :=
  ![![![(0, 1), (1, -Complex.I)], ![(1, -1), (1, 0)]],
    ![![(1, 1), (1, 0)], ![(0, 1), (1, Complex.I)]]] (c 0) (c 1) (c 2)

/-- Odbicie lustrzane o ładunku `-1`. -/
def seedAntiHedgehog (c : Fin 3 → Fin 2) : SeedPair :=
  ![![![(0, 1), (1, Complex.I)], ![(1, -1), (1, 0)]],
    ![![(1, 1), (1, 0)], ![(0, 1), (1, -Complex.I)]]] (c 0) (c 1) (c 2)

private lemma red_eq_of {x c : ℝ} (z : ℤ) (h1 : -Real.pi < c) (h2 : c ≤ Real.pi)
    (hx : x = c + z * (2 * Real.pi)) : red x = c := by
  unfold red
  rw [toIocMod_eq_iff]
  exact ⟨⟨h1, by linarith⟩, z, by rw [hx, zsmul_eq_mul]⟩

private lemma hedgehog_edge (l : Fin 3 × Fin 2 × Fin 2) :
    seedEdgePhase seedHedgehog l =
      ![![![0, 0], ![Real.pi, 0]], ![![Real.pi, 0], ![0, 0]],
        ![![-(Real.pi / 2), 0], ![0, Real.pi / 2]]] l.1 l.2.1 l.2.2 := by
  obtain ⟨k, a, b⟩ := l
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [seedEdgePhase, edgeVertex, seedHedgehog, pairInner, Complex.arg_neg_one,
          Complex.arg_I, Complex.arg_neg_I]

private lemma antiHedgehog_edge (l : Fin 3 × Fin 2 × Fin 2) :
    seedEdgePhase seedAntiHedgehog l =
      ![![![0, 0], ![Real.pi, 0]], ![![Real.pi, 0], ![0, 0]],
        ![![Real.pi / 2, 0], ![0, -(Real.pi / 2)]]] l.1 l.2.1 l.2.2 := by
  obtain ⟨k, a, b⟩ := l
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    simp [seedEdgePhase, edgeVertex, seedAntiHedgehog, pairInner, Complex.arg_neg_one,
          Complex.arg_I, Complex.arg_neg_I]

theorem cubeCharge_hedgehog : cubeCharge seedHedgehog = 1 := by
  have hf : ∀ p, red (facePhase cubeIncidence (seedEdgePhase seedHedgehog) p) =
      if p.1 = 2 then 0 else Real.pi / 2 := by
    intro p
    obtain ⟨d, s⟩ := p
    have hp := Real.pi_pos
    fin_cases d <;> fin_cases s <;>
      simp only [facePhase, hedgehog_edge, Fintype.sum_prod_type, Fin.sum_univ_three,
                 Fin.sum_univ_two] <;>
      simp [cubeIncidence] <;>
      first
      | exact red_eq_of 0 (by linarith) (by linarith) (by push_cast; linarith)
      | exact red_eq_of (-1) (by linarith) (by linarith) (by push_cast; linarith)
      | exact red_eq_of 1 (by linarith) (by linarith) (by push_cast; linarith)
  rw [cubeCharge, Finset.sum_congr rfl fun p _ => hf p]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  field_simp
  ring

theorem cubeCharge_antiHedgehog : cubeCharge seedAntiHedgehog = -1 := by
  have hf : ∀ p, red (facePhase cubeIncidence (seedEdgePhase seedAntiHedgehog) p) =
      if p.1 = 2 then 0 else -(Real.pi / 2) := by
    intro p
    obtain ⟨d, s⟩ := p
    have hp := Real.pi_pos
    fin_cases d <;> fin_cases s <;>
      simp only [facePhase, antiHedgehog_edge, Fintype.sum_prod_type, Fin.sum_univ_three,
                 Fin.sum_univ_two] <;>
      simp [cubeIncidence] <;>
      first
      | exact red_eq_of 0 (by linarith) (by linarith) (by push_cast; linarith)
      | exact red_eq_of 1 (by linarith) (by linarith) (by push_cast; linarith)
  rw [cubeCharge, Finset.sum_congr rfl fun p _ => hf p]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  field_simp
  ring

theorem exists_cubeCharge_one : ∃ u : (Fin 3 → Fin 2) → SeedPair, cubeCharge u = 1 :=
  ⟨seedHedgehog, cubeCharge_hedgehog⟩

#print axioms latticeMonopoleCharge_isInt
#print axioms latticeMonopoleCharge_no_half
#print axioms sum_latticeMonopoleCharge_eq_zero
#print axioms cube_faces_are_squares
#print axioms unitCube_closed
#print axioms cubeCharge_isInt
#print axioms cubeCharge_no_half
#print axioms cubeCharge_hedgehog
#print axioms cubeCharge_antiHedgehog
#print axioms exists_cubeCharge_one

end SeedCore.L5_MonopoleChargeBianchi
