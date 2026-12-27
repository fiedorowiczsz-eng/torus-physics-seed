import SeedCore.V5.Charge.ChargeCDivisor

/-!
# Arytmetyczne kryterium włożenia danych

Nośnik musi zawierać ładunki przeciwnych znaków. Po podzieleniu
przez q pozostają na nim liczby całkowite o NWD równym jeden.
Nie żądamy tego od smaków spoza nośnika. Kryterium dotyczy włożenia
danych bez warunków regularności, zachowania liczby, energii i prądów.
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
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} {d : Model ι} {q : ℝ}

def PrimitiveSupport (d : Model ι) (q : ℝ) : Prop :=
  ∃ (S : Finset ι) (k : ι → ℤ),
    (∃ i ∈ S, ∃ j ∈ S, d.Q i * d.Q j < 0) ∧
    (∀ i ∈ S, d.Q i = (k i : ℝ) * q) ∧ (S.gcd fun i => (k i).natAbs) = 1

theorem primitive_support_iff (d : Model ι) (hq : q ≠ 0) :
    PeriodSupport d q ↔ PrimitiveSupport d q := by
  classical
  constructor
  · rintro ⟨S,hc,h⟩
    have hm (i : ι) : ∃ k : ℤ, i ∈ S → d.Q i = (k : ℝ) * q := by
      by_cases hi : i ∈ S
      · obtain ⟨k,hk⟩ := period_multiple hq ((h _).mpr (phase_period hq) i hi)
        exact ⟨k,fun _ => hk⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose k hk using hm
    refine ⟨S,k,hc,hk,phase_gcd_one hq (fun t ht => (h t).mp ?_)⟩
    intro i hi
    rw [hk i hi]
    exact (phase_finset_gcd S k q t).mpr ht i hi
  · rintro ⟨S,k,hc,hk,hg⟩
    refine ⟨S,hc,fun t => ?_⟩
    have he : (∀ i ∈ S, phase (d.Q i) t = 1) ↔
        (∀ i ∈ S, phase ((k i : ℝ) * q) t = 1) := by
      exact forall_congr' fun i => forall_congr' fun hi => by rw [hk i hi]
    rw [he,phase_finset_gcd,hg,Nat.cast_one,one_mul]

variable [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem state_code_arithmetic_iff (d : Model ι) (hq : q ≠ 0) :
    (∃ F : State2 n → World n ι, StateCode d q F) ↔ PrimitiveSupport d q :=
  (state_code_iff d hq).trans (primitive_support_iff d hq)

/-- W dowolnym włożeniu dla każdego dopuszczalnego wejścia z materią
NWD dotyczy dokładnie obsadzonych smaków, a nie większego zbioru. -/
theorem StateCode.occupied_gcd {F : State2 n → World n ι} (h : StateCode d q F)
    (hq : q ≠ 0) {s : State2 n} (hs : s.1 ≠ 0) {S : Finset ι}
    (hS : ∀ i, i ∈ S ↔ (F s).1.2.2 i ≠ 0) {k : ι → ℤ}
    (hk : ∀ i ∈ S, d.Q i = (k i : ℝ) * q) :
    (S.gcd fun i => (k i).natAbs) = 1 := by
  apply phase_gcd_one hq
  intro t ht
  apply (h.period hs t).mp
  intro i hi
  have hm := (hS i).mpr hi
  rw [hk i hm]
  exact (phase_finset_gcd S k q t).mpr ht i hm

end SeedCore.V5.ChargeC
