import SeedCore.V5.Witness.PairNAlignment
import SeedCore.V5.YangMills.B1Cap

/-!
# Porównanie całych przebiegów z modelami 36A

Warunki na materię pochodzą z jednego przekroju czasowego. Dla dowolnej
pełnej trajektorii startującej z tych samych danych pozostaje wyłącznie
test pola magnetycznego. Nie żądamy od niej ani osiowości, ani zamrożenia
Higgsa, ani ograniczenia przestrzeni dopuszczalnych wariacji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5 SeedCore.V5.B1Restrict
open SeedCore.V5.B1YM (Couplings Phase Physical number Gauge gauge)
open SeedCore.V5.B1Bridge (axisState axisPath axis_physical G)

def params (lam v : ℝ) (hl : 0 ≤ lam) : Couplings := ⟨0,0,0,lam,v,hl⟩

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q lam v : ℝ}
variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem matrix_gauss (hu : normSq u = 1)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (h₀ : Split (P 0) (D 0)) (hg : jrGauss u q 0 (paired u P D 0, A 0, E 0) = 0)
    (t : ℝ) (x : Sites n) : G q (axisPath u q (paired u P D) A E t) x = 0 :=
  (B1Bridge.G_iff (q := q) (axisState u q (paired u P D t) (A t) (E t))
    (axis_physical hu q _ _ _)).mpr (gauss_without_background hu h h₀ hg t) x

theorem cap_match_iff (hu : normSq u = 1) (hq : q ≠ 0) {hl : 0 ≤ lam}
    (hv : lam = 0 ∨ v ^ 2 = 1)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (h₀ : Split (P 0) (D 0)) {z : ℝ → Phase n}
    (hz : B1General.motion (params lam v hl) (capEnergy q) q z)
    (hi : z 0 = axisState u q (paired u P D 0) (A 0) (E 0)) :
    z = axisPath u q (paired u P D) A E ↔ ∀ t, halfBranch q (A t) := by
  refine (B1Cap.match_full (c := params lam v hl) (Ψ := paired u P D)
    (A := A) (E := E) (z := z) hu hq h hz hi).trans ?_
  exact and_iff_left ⟨fun t => (aligned_of_initial hu hv h h₀ t).1,
    fun t => (aligned_of_initial hu hv h h₀ t).2.2⟩

theorem wilson_match_iff (hu : normSq u = 1) (hq : q ≠ 0) {hl : 0 ≤ lam}
    (hv : lam = 0 ∨ v ^ 2 = 1)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (h₀ : Split (P 0) (D 0)) {z : ℝ → Phase n}
    (hz : B1Bridge.motion (params lam v hl) q z)
    (hi : z 0 = axisState u q (paired u P D 0) (A 0) (E 0)) :
    z = axisPath u q (paired u P D) A E ↔ ∀ t, flux (A t) = 0 := by
  refine (B1Bridge.match_full (c := params lam v hl) (Ψ := paired u P D)
    (A := A) (E := E) (z := z) hu hq h hz hi).trans ?_
  exact and_iff_left ⟨fun t => (aligned_of_initial hu hv h h₀ t).1,
    fun t => (aligned_of_initial hu hv h h₀ t).2.2⟩

theorem cap_exact_of_initial (hu : normSq u = 1) (hq : q ≠ 0) (hl : 0 ≤ lam)
    (hv : lam = 0 ∨ v ^ 2 = 1)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E) (h₀ : Split (P 0) (D 0))
    (hs : capSmall u 0 0 0 q (paired u P D 0, A 0, E 0)) :
    (∀ t, openBranch (2*q) (A t)) ∧ ∀ z : ℝ → Phase n,
      (z 0 = axisState u q (paired u P D 0) (A 0) (E 0) ∧
        B1General.motion (params lam v hl) (capEnergy q) q z) ↔
      z = axisPath u q (paired u P D) A E := by
  have hb (t) : openBranch (2*q) (A t) := capSmall_open hs (jrEM_uniform_bound hu h t)
  have he (t) : halfBranch q (A t) := (halfBranch_iff q _).mpr (closed_of_open (hb t))
  refine ⟨hb, fun z => ⟨fun hz => (cap_match_iff hu hq hv h h₀ hz.2 hz.1).mpr he, ?_⟩⟩
  rintro rfl
  exact ⟨rfl, (cap_lift_iff (lam := lam) (v := v) hu hq h).mpr
    ⟨he, fun t => (aligned_of_initial hu hv h h₀ t).1,
      fun t => (aligned_of_initial hu hv h h₀ t).2.2⟩⟩

theorem wilson_impossible (hu : normSq u = 1) (hq : q ≠ 0) (hl : 0 ≤ lam) (v : ℝ)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (hf : ∃ t, flux (A t) ≠ 0) :
    ¬B1Bridge.motion (params lam v hl) q (axisPath u q (paired u P D) A E) := by
  obtain ⟨t,ht⟩ := hf
  exact fun hw => ht (((B1Bridge.simultaneous (c := params lam v hl) hu hq h).mp hw).1 t)

theorem cap_impossible (hu : normSq u = 1) (hq : q ≠ 0) (hl : 0 ≤ lam) (v : ℝ)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (hf : ∃ t, ¬halfBranch q (A t)) :
    ¬B1General.motion (params lam v hl) (capEnergy q) q (axisPath u q (paired u P D) A E) := by
  obtain ⟨t,ht⟩ := hf
  exact fun hw => ht (((cap_lift_iff (lam := lam) (v := v) hu hq h).mp hw).1 t)

end SeedCore.V5.PairN
