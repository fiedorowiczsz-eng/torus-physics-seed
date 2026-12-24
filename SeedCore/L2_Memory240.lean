import SeedCore.L1_Clock12_60
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# SeedCore.L2_Memory240 — Warstwa 2: Bariera 2-bitowa R72 i kanoniczna karta 240 adresów

1. Z tożsamości Blocha-Hopfa (`L0_Seed.bloch_radius_identity`) dowodzi się bariery R72:
   na ustalonym promieniu `normSq` i ustalonej tarczy `blochC` istnieją co najwyżej 2 stany (`±X`),
   więc nie da się tam zakodować pary bitów `Bool × Bool`.
2. Rozłożenie na 4 historie × 60 taktów tarczy daje dokładnie 240 adresów `Place240`,
   izomorficznych z pudełkiem współrzędnych `Box240 = Fin 6 × Fin 4 × Fin 10` i przesunięciami `(20, 15, 12) mod 60`.
-/

set_option autoImplicit false

namespace SeedCore.L2_Memory240

open SeedCore

/-- **R72 (Część 1):** Ustalone `N` i `C` na parze `SeedPair` dopuszczają co najwyżej 2 promienie (`u` lub `J u`). -/
theorem r72_single_ray_at_most_two (u v : L0_Seed.SeedPair)
    (hN : L0_Seed.normSq v = L0_Seed.normSq u)
    (hC : L0_Seed.blochC v = L0_Seed.blochC u) :
    (L0_Seed.blochX v = L0_Seed.blochX u ∧ L0_Seed.blochC v = L0_Seed.blochC u) ∨
    (L0_Seed.blochX v = L0_Seed.blochX (L0_Seed.J u) ∧
      L0_Seed.blochC v = L0_Seed.blochC (L0_Seed.J u)) := by
  have hx : L0_Seed.blochX v ^ 2 = L0_Seed.blochX u ^ 2 := by
    have hv := L0_Seed.bloch_radius_identity v
    have hu := L0_Seed.bloch_radius_identity u
    rw [hN, hC] at hv
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with hx_pos | hx_neg
  · exact Or.inl ⟨hx_pos, hC⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rw [L0_Seed.J_negates_blochX]
      exact hx_neg
    · rw [L0_Seed.J_fixes_blochC]
      exact hC

/-- **R72 (Część 2 — Bariera 2-bitowa):** Żaden dekoder na ustalonym `(N, C)` nie odczyta 4 różnych par bitów. -/
theorem r72_no_two_bits_on_single_dial (u : L0_Seed.SeedPair)
    (decode : ℝ × ℂ → Bool × Bool) :
    ¬ ∀ b : Bool × Bool, ∃ v : L0_Seed.SeedPair,
      L0_Seed.normSq v = L0_Seed.normSq u ∧
      L0_Seed.blochC v = L0_Seed.blochC u ∧
      decode (L0_Seed.blochX v, L0_Seed.blochC v) = b := by
  intro h
  let bBad : Bool × Bool :=
    (!(decode (L0_Seed.blochX u, L0_Seed.blochC u)).1,
     !(decode (L0_Seed.blochX (L0_Seed.J u), L0_Seed.blochC (L0_Seed.J u))).2)
  obtain ⟨v, hN, hC, hv⟩ := h bBad
  rcases r72_single_ray_at_most_two u v hN hC with ⟨hx, hc⟩ | ⟨hx, hc⟩
  · rw [hx, hc] at hv
    have e1 := congrArg Prod.fst hv
    simp [bBad] at e1
  · rw [hx, hc] at hv
    have e2 := congrArg Prod.snd hv
    simp [bBad] at e2

/-- Dwa bity historii rozróżniające 4 gałęzie rejestru. -/
abbrev HistoryBits : Type := Bool × Bool

/-- Kanoniczna przestrzeń `4 × 60 = 240` miejsc tarcza-historia. -/
abbrev Place240 : Type := HistoryBits × Fin 60

/-- Kanoniczne pudełko `6 × 4 × 10 = 240` współrzędnych siatki. -/
abbrev Box240 : Type := Fin 6 × Fin 4 × Fin 10

def flipA (b : HistoryBits) : HistoryBits := (!b.1, b.2)
def flipB (b : HistoryBits) : HistoryBits := (b.1, !b.2)
def flipAB (b : HistoryBits) : HistoryBits := (!b.1, !b.2)

def shiftMod60 (k : ℕ) (t : Fin 60) : Fin 60 :=
  ⟨(t.val + k) % 60, Nat.mod_lt _ (by decide)⟩

def eastPlace (p : Place240) : Place240 := (flipA p.1, shiftMod60 20 p.2)
def northPlace (p : Place240) : Place240 := (flipB p.1, shiftMod60 15 p.2)
def upPlace (p : Place240) : Place240 := (flipAB p.1, shiftMod60 12 p.2)

def stepX (x : Box240) : Box240 :=
  (⟨(x.1.val + 1) % 6, Nat.mod_lt _ (by decide)⟩, x.2.1, x.2.2)

def stepY (x : Box240) : Box240 :=
  (x.1, ⟨(x.2.1.val + 1) % 4, Nat.mod_lt _ (by decide)⟩, x.2.2)

def stepZ (x : Box240) : Box240 :=
  (x.1, x.2.1, ⟨(x.2.2.val + 1) % 10, Nat.mod_lt _ (by decide)⟩)

/-- Adresowanie 240 stanów na bazie przesunięć `(20, 15, 12) mod 60` i parzystości bitów. -/
def route240 (a b c : ℕ) : Place240 :=
  ((decide ((a + c) % 2 = 1), decide ((b + c) % 2 = 1)),
   ⟨(20 * a + 15 * b + 12 * c) % 60, Nat.mod_lt _ (by decide)⟩)

def locate240 (x : Box240) : Place240 :=
  route240 x.1.val x.2.1.val x.2.2.val

theorem card_place240 : Fintype.card Place240 = 240 := by
  simp [Place240, HistoryBits]

theorem card_box240 : Fintype.card Box240 = 240 := by
  simp [Box240]

private lemma mod2_of_decide_eq {m n : ℕ}
    (h : decide (m % 2 = 1) = decide (n % 2 = 1)) : m % 2 = n % 2 := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm0 | hm1 <;> rcases hn with hn0 | hn1
  · rw [hm0, hn0]
  · simp [hm0, hn1] at h
  · simp [hm1, hn0] at h
  · rw [hm1, hn1]

private lemma mod3_reduce (a b c : ℕ) : (20 * a + 15 * b + 12 * c) % 3 = (2 * a) % 3 := by
  have e : 20 * a + 15 * b + 12 * c = 2 * a + 3 * (6 * a + 5 * b + 4 * c) := by ring
  rw [e, Nat.add_mul_mod_self_left]

private lemma mod4_reduce (a b c : ℕ) : (20 * a + 15 * b + 12 * c) % 4 = (3 * b) % 4 := by
  have e : 20 * a + 15 * b + 12 * c = 3 * b + 4 * (5 * a + 3 * b + 3 * c) := by ring
  rw [e, Nat.add_mul_mod_self_left]

private lemma mod5_reduce (a b c : ℕ) : (20 * a + 15 * b + 12 * c) % 5 = (2 * c) % 5 := by
  have e : 20 * a + 15 * b + 12 * c = 2 * c + 5 * (4 * a + 3 * b + 2 * c) := by ring
  rw [e, Nat.add_mul_mod_self_left]

theorem locate240_injective : Function.Injective locate240 := by
  intro x y hxy
  rcases x with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩⟩
  rcases y with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩⟩
  simp only [locate240, route240, Prod.mk.injEq, Fin.ext_iff] at hxy
  rcases hxy with ⟨⟨hbit1, hbit2⟩, hmod60⟩
  have hm1 : (a₁ + c₁) % 2 = (a₂ + c₂) % 2 := mod2_of_decide_eq hbit1
  have hm2 : (b₁ + c₁) % 2 = (b₂ + c₂) % 2 := mod2_of_decide_eq hbit2
  have hmod3 : (20 * a₁ + 15 * b₁ + 12 * c₁) % 3 = (20 * a₂ + 15 * b₂ + 12 * c₂) % 3 := by
    have e1 := Nat.mod_mod_of_dvd (20 * a₁ + 15 * b₁ + 12 * c₁) (by decide : 3 ∣ 60)
    have e2 := Nat.mod_mod_of_dvd (20 * a₂ + 15 * b₂ + 12 * c₂) (by decide : 3 ∣ 60)
    rw [← e1, ← e2, hmod60]
  have hmod4 : (20 * a₁ + 15 * b₁ + 12 * c₁) % 4 = (20 * a₂ + 15 * b₂ + 12 * c₂) % 4 := by
    have e1 := Nat.mod_mod_of_dvd (20 * a₁ + 15 * b₁ + 12 * c₁) (by decide : 4 ∣ 60)
    have e2 := Nat.mod_mod_of_dvd (20 * a₂ + 15 * b₂ + 12 * c₂) (by decide : 4 ∣ 60)
    rw [← e1, ← e2, hmod60]
  have hmod5 : (20 * a₁ + 15 * b₁ + 12 * c₁) % 5 = (20 * a₂ + 15 * b₂ + 12 * c₂) % 5 := by
    have e1 := Nat.mod_mod_of_dvd (20 * a₁ + 15 * b₁ + 12 * c₁) (by decide : 5 ∣ 60)
    have e2 := Nat.mod_mod_of_dvd (20 * a₂ + 15 * b₂ + 12 * c₂) (by decide : 5 ∣ 60)
    rw [← e1, ← e2, hmod60]
  rw [mod3_reduce, mod3_reduce] at hmod3
  rw [mod4_reduce, mod4_reduce] at hmod4
  rw [mod5_reduce, mod5_reduce] at hmod5
  have hb : b₁ = b₂ := by omega
  subst hb
  have hc2 : c₁ % 2 = c₂ % 2 := by omega
  have hc5 : c₁ % 5 = c₂ % 5 := by omega
  have hc : c₁ = c₂ := by omega
  subst hc
  have ha2 : a₁ % 2 = a₂ % 2 := by omega
  have ha3 : a₁ % 3 = a₂ % 3 := by omega
  have ha : a₁ = a₂ := by omega
  subst ha
  rfl

theorem locate240_bijective : Function.Bijective locate240 := by
  refine (Fintype.bijective_iff_injective_and_card locate240).mpr ?_
  refine ⟨locate240_injective, ?_⟩
  rw [card_box240, card_place240]

/-- Kanoniczna bijekcja między siatką współrzędnych `Box240` a kartą historii tarczy `Place240`. -/
noncomputable def chart240 : Box240 ≃ Place240 :=
  Equiv.ofBijective locate240 locate240_bijective

private lemma route240_reduced (a b c : ℕ) :
    route240 (a % 6) (b % 4) (c % 10) = route240 a b c := by
  have hm (p q k : ℕ) (hk : 2 ∣ k) : ((p % k) + q) % 2 = (p + q) % 2 := by
    rw [Nat.add_mod (p % k), Nat.mod_mod_of_dvd _ hk, ← Nat.add_mod]
  have hs : (20 * (a % 6) + 15 * (b % 4) + 12 * (c % 10)) % 60 =
      (20 * a + 15 * b + 12 * c) % 60 := by
    have e : 20 * a + 15 * b + 12 * c =
        20 * (a % 6) + 15 * (b % 4) + 12 * (c % 10) +
          60 * (2 * (a / 6) + b / 4 + 2 * (c / 10)) := by
      have ha := Nat.mod_add_div a 6
      have hb := Nat.mod_add_div b 4
      have hc := Nat.mod_add_div c 10
      omega
    rw [e, Nat.add_mul_mod_self_left]
  have hb1 : (a % 6 + c % 10) % 2 = (a + c) % 2 := by
    rw [hm a (c % 10) 6 (by decide), add_comm a (c % 10), hm c a 10 (by decide), add_comm c a]
  have hb2 : (b % 4 + c % 10) % 2 = (b + c) % 2 := by
    rw [hm b (c % 10) 4 (by decide), add_comm b (c % 10), hm c b 10 (by decide), add_comm c b]
  simp only [route240, hb1, hb2, hs]

private lemma decide_succ_mod2 (n : ℕ) :
    decide ((n + 1) % 2 = 1) = !decide (n % 2 = 1) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h' : (n + 1) % 2 = 1 := by omega
    simp [h0, h']
  · have h' : (n + 1) % 2 = 0 := by omega
    simp [h1, h']

/-- Równoważność ruchów na `Box240` i przesunięć `(20, 15, 12)` na `Place240`. -/
theorem locate240_equivariant (x : Box240) :
    locate240 (stepX x) = eastPlace (locate240 x) ∧
    locate240 (stepY x) = northPlace (locate240 x) ∧
    locate240 (stepZ x) = upPlace (locate240 x) := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  have hrx : locate240 (stepX (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)) = route240 (a + 1) b c := by
    unfold locate240 stepX
    simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using route240_reduced (a + 1) b c
  have hry : locate240 (stepY (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)) = route240 a (b + 1) c := by
    unfold locate240 stepY
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using route240_reduced a (b + 1) c
  have hrz : locate240 (stepZ (⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩)) = route240 a b (c + 1) := by
    unfold locate240 stepZ
    simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using route240_reduced a b (c + 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [hrx]
    unfold eastPlace flipA shiftMod60 locate240 route240
    refine Prod.ext (Prod.ext ?_ rfl) (Fin.ext ?_)
    · rw [show a + 1 + c = (a + c) + 1 by omega, decide_succ_mod2]
    · simp only [Nat.mod_add_mod]
      ring_nf
  · rw [hry]
    unfold northPlace flipB shiftMod60 locate240 route240
    refine Prod.ext (Prod.ext rfl ?_) (Fin.ext ?_)
    · rw [show b + 1 + c = (b + c) + 1 by omega, decide_succ_mod2]
    · simp only [Nat.mod_add_mod]
      ring_nf
  · rw [hrz]
    unfold upPlace flipAB shiftMod60 locate240 route240
    refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext ?_)
    · rw [show a + (c + 1) = (a + c) + 1 by omega, decide_succ_mod2]
    · rw [show b + (c + 1) = (b + c) + 1 by omega, decide_succ_mod2]
    · simp only [Nat.mod_add_mod]
      ring_nf

end SeedCore.L2_Memory240
