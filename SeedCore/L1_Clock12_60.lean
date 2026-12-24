import SeedCore.L0_Seed
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# SeedCore.L1_Clock12_60 — Warstwa 1: Wymuszony zegar 12 i bezprzeniesieniowy okres 60

Wynika bezpośrednio z tarczy `L0_Seed.F_advances_blochC`:
1. Każde złożenie `F(ω)^[k]` obraca tarczę zegarową `L0_Seed.blochC` o `(phaseStep ω)^k`.
2. Ekstrema rzędu 3 i nieparzyste rzędu 4 wymuszają okres `12 * d` (`Odd d`).
3. Dołożenie trzeciego autonomicznego rejestru (pierwsze rzędy `3, 4, 5`) daje minimalny okres `60`
   i izomorfizm pierścieniowy CRT `ZMod 60 ≃+* ZMod 3 × ZMod 4 × ZMod 5` (spaw z `LekcjaModulo`).
-/

set_option autoImplicit false

namespace SeedCore.L1_Clock12_60

open SeedCore

/-- Krok tarczy zegara na kole fazowym: `(e^{iω})² = e^{2iω}`. -/
noncomputable def phaseStep (ω : ℝ) : ℂ :=
  (L0_Seed.rot ω) ^ 2

theorem iterate_F_blochC (ω : ℝ) (u : L0_Seed.SeedPair) (k : ℕ) :
    L0_Seed.blochC ((L0_Seed.F ω)^[k] u) = (phaseStep ω) ^ k * L0_Seed.blochC u := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', L0_Seed.F_advances_blochC, ih]
    simp only [phaseStep]
    ring

theorem fourth_root (z : ℂ) (h : z ^ 2 = -1) : orderOf z = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  constructor
  · rw [show 4 = 2 * 2 by decide, pow_mul, h]
    norm_num
  · intro j hj _ e
    interval_cases j
    · rw [pow_one] at e
      rw [e] at h
      norm_num at h
    · rw [h] at e
      norm_num at e
    · rw [pow_succ, h, neg_one_mul] at e
      have l : z = -1 := neg_eq_iff_eq_neg.mp e
      rw [l] at h
      norm_num at h

theorem third_root (z : ℂ) (h : z ^ 2 + z + 1 = 0) : orderOf z = 3 := by
  rw [orderOf_eq_iff (by decide : 0 < 3)]
  have a : z ^ 3 = 1 := by linear_combination (z - 1) * h
  have b : z ≠ 1 := by
    intro e
    rw [e] at h
    norm_num at h
  refine ⟨a, ?_⟩
  intro j hj _ e
  interval_cases j
  · exact b ((pow_one z).symm.trans e)
  · rw [pow_succ, e, one_mul] at a
    exact b a

theorem order_twelve_forced {z : ℂ} {p q : ℕ}
    (ht : orderOf (z ^ p) = 3) (hq : Odd q) (hf : orderOf (z ^ q) = 4) :
    ∃ d : ℕ, Odd d ∧ orderOf z = 12 * d := by
  have a : 3 ∣ orderOf z := ht ▸ orderOf_pow_dvd (x := z) p
  have b : 4 ∣ orderOf z := hf ▸ orderOf_pow_dvd (x := z) q
  have t : orderOf z ∣ q * 4 := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, ← hf]
    exact pow_orderOf_eq_one _
  have j : ¬ 8 ∣ orderOf z := by
    intro e
    have h := e.trans t
    obtain ⟨r, hr⟩ := hq
    omega
  exact ⟨orderOf z / 12, ⟨orderOf z / 24, by omega⟩, by omega⟩

theorem dial_return_iff (ω : ℝ) (u : L0_Seed.SeedPair)
    (hc : L0_Seed.blochC u ≠ 0) (j : ℕ) :
    L0_Seed.blochC ((L0_Seed.F ω)^[j] u) = L0_Seed.blochC u ↔ orderOf (phaseStep ω) ∣ j := by
  rw [iterate_F_blochC, orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun e => mul_right_cancel₀ hc (e.trans (one_mul _).symm),
         fun e => by rw [e, one_mul]⟩

/-- Minimalny okres łączący dzielnik `12` i trzecią liczbę pierwszą `5` to dokładnie `60`. -/
theorem min_three_prime_clock_60 {n : ℕ} (h12 : 12 ∣ n) (h5 : 5 ∣ n) (hpos : 0 < n) :
    60 ≤ n ∧ 60 ∣ n := by
  have hdvd : 60 ∣ n := by
    have hc : Nat.Coprime 12 5 := by decide
    exact hc.mul_dvd_of_dvd_of_dvd h12 h5
  exact ⟨Nat.le_of_dvd hpos hdvd, hdvd⟩

/-- Kanoniczny bezprzeniesieniowy izomorfizm zegara 60 z trzema rejestrami CRT `3 × 4 × 5`. -/
noncomputable def crt60RingEquiv : ZMod 60 ≃+* ZMod 3 × ZMod 4 × ZMod 5 :=
  let e12_5 : ZMod 60 ≃+* ZMod 12 × ZMod 5 :=
    ZMod.chineseRemainder (by decide : Nat.Coprime 12 5)
  let e3_4 : ZMod 12 ≃+* ZMod 3 × ZMod 4 :=
    ZMod.chineseRemainder (by decide : Nat.Coprime 3 4)
  { toFun := fun x => ((e3_4 (e12_5 x).1).1, (e3_4 (e12_5 x).1).2, (e12_5 x).2)
    invFun := fun y => e12_5.symm (e3_4.symm (y.1, y.2.1), y.2.2)
    left_inv := fun x => by simp
    right_inv := fun ⟨a, b, c⟩ => by simp
    map_mul' := fun x y => by simp
    map_add' := fun x y => by simp }

end SeedCore.L1_Clock12_60
