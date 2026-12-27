import SeedCore.V5.Charge.ChargeCOrbitPeriod

/-!
# Dokładna minimalność bez wymogu regularności włożenia

Dla pełnych danych i cechowania wystarczą dwa smaki. Jeśli moduły
wszystkich ładunków są mniejsze od 2|q|, włożenie istnieje dokładnie
wtedy, gdy występują obie wagi ±q. Dla dowolnych większych wartości
pozostaje niezależna konieczność zgodności okresów obsadzonych smaków.
Nigdzie nie wymagamy lokalności w dolnym oszacowaniu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {d : Model ι} {q : ℝ} {F : State2 n → World n ι}

theorem StateCode.two_le (h : StateCode d q F) (hq : q ≠ 0) : 2 ≤ Fintype.card ι := by
  obtain ⟨i,j,hij⟩ := h.opposite hq
  have hn : i ≠ j := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt hij
  have hf : Function.Injective (![i,j] : Fin 2 → ι) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [hn,hn.symm]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hf

/-- Niezmienione sprzężenia, tryb, orientacje i normalizacja.
Można dobrać jedynie funkcję ładunku Q i samo włożenie. -/
theorem state_code_card_iff (d : Model ι) (hq : q ≠ 0) :
    (∃ (Q : ι → ℝ) (F : State2 n → World n ι), StateCode {d with Q := Q} q F) ↔
      2 ≤ Fintype.card ι := by
  classical
  refine ⟨fun ⟨_,_,h⟩ => h.two_le hq,fun h => ?_⟩
  let e := (Fintype.equivFin ι).symm
  let i := e ⟨0,by omega⟩
  let j := e ⟨1,by omega⟩
  have hij : i ≠ j := fun hh => by
    have hu := congrArg Fin.val (e.injective hh)
    exact Nat.zero_ne_one hu
  let Q : ι → ℝ := fun k => if k = i then -q else if k = j then q else 0
  refine ⟨Q,_,packedWorld_code (d := {d with Q := Q}) hij ?_ ?_ (fun _ _ => 1) 0⟩
  · simp [Q]
  · simp [Q,hij.symm]

theorem StateCode.small_weight (h : StateCode d q F) (hq : q ≠ 0)
    {i : ι} {s : State2 n} (hi : (F s).1.2.2 i ≠ 0)
    (hne : d.Q i ≠ 0) (hb : |d.Q i| < 2 * |q|) : d.Q i = -q ∨ d.Q i = q := by
  obtain ⟨k,hk⟩ := h.multiple hq hi
  rw [hk,abs_mul] at hb
  have hu : |(k : ℝ)| < 2 := (mul_lt_mul_iff_left₀ (abs_pos.mpr hq)).mp hb
  have hv : |k| < (2 : ℤ) := by exact_mod_cast hu
  have hn : k ≠ 0 := by
    rintro rfl
    simp [hk] at hne
  have hkv := abs_lt.mp hv
  have hh : k = -1 ∨ k = 1 := by omega
  rcases hh with rfl | rfl <;> simp [hk]

theorem StateCode.small_pair (h : StateCode d q F) (hq : q ≠ 0)
    (hb : ∀ i, |d.Q i| < 2 * |q|) {s : State2 n} (hs : s.1 ≠ 0)
    (hg : twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0) :
    ∃ i j, d.Q i = -q ∧ d.Q j = q ∧ (F s).1.2.2 i ≠ 0 ∧ (F s).1.2.2 j ≠ 0 := by
  obtain ⟨i,j,hij,hi,hj⟩ := h.charged_pair hq hs hg
  have ha := h.small_weight hq hi (left_ne_zero_of_mul hij.ne) (hb i)
  have hc := h.small_weight hq hj (right_ne_zero_of_mul hij.ne) (hb j)
  rcases ha with h₁ | h₁ <;> rcases hc with h₂ | h₂
  · rw [h₁,h₂] at hij
    exact ((mul_self_nonneg _).not_gt hij).elim
  · exact ⟨i,j,h₁,h₂,hi,hj⟩
  · exact ⟨j,i,h₂,h₁,hj,hi⟩
  · rw [h₁,h₂] at hij
    exact ((mul_self_nonneg _).not_gt hij).elim

theorem state_code_small_iff (d : Model ι) (hq : q ≠ 0) (hb : ∀ i, |d.Q i| < 2 * |q|) :
    (∃ F : State2 n → World n ι, StateCode d q F) ↔
      (∃ i, d.Q i = -q) ∧ (∃ j, d.Q j = q) := by
  constructor
  · rintro ⟨F,h⟩
    let s : State2 n := (((fun _ => ((1,0),0)),(fun _ => ((1,0),0))),0,0)
    have hg : twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0 := by
      funext z
      simp [s,twoSpeciesGauss,divergence,diff]
    have hn : s.1 ≠ 0 := by
      intro he
      have hh := congrArg (fun p : DiracField n × DiracField n => (p.1 0).1.1) he
      exact one_ne_zero (show (1 : ℂ) = 0 from hh)
    obtain ⟨i,j,hi,hj,_⟩ := h.small_pair hq hb hn hg
    exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have hij : i ≠ j := by
      rintro rfl
      exact hq (by linarith)
    exact ⟨_,packedWorld_code hij hi hj (fun _ _ => 1) 0⟩

end SeedCore.V5.ChargeC
