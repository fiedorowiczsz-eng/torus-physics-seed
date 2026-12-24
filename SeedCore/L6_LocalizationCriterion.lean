import SeedCore.L6_StandingModes

/-! # Wzmocnione kryterium lokalizacji i dwa niezależne testy świadka -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalizationCriterion
open SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)

def FlatSourceFree (s : PhysicalSolitonLocalizationGate) : Prop :=
  ∀ N, 3 ≤ N → ∀ t, let u := s.sol N t
    u.2.2 = 0 ∧ flux u.2.1 = 0 ∧ twoSpeciesCurrent 1 1 u.2.1 u.1.1 u.1.2 = 0 ∧
      (∀ x, diracDensity (u.1.1 x) = diracDensity (u.1.2 x))

theorem flat_source_free : FlatSourceFree gate := by
  intro N _ t
  refine ⟨rfl,?_,no_current _ _ _,?_⟩
  · exact funext fun a => funext fun b => funext (flux_zero _ a b)
  · intro x
    change diracDensity (wave N 1 (blend N (plus N t) (minus N t)) x) =
      diracDensity (wave N (-1) (blend N (plus N t) (minus N t)) x)
    rw [wave_density,wave_density]

def BoundedSecondMoment (s : PhysicalSolitonLocalizationGate) : Prop :=
  ∃ M : ℝ, ∀ N, 3 ≤ N → ∀ t, let u := s.sol N t
    moment2 N 1 u.2.1 u.1.1 ≤ M ∧ moment2 N (-1) u.2.1 u.1.2 ≤ M

theorem second_moment_unbounded : ¬ BoundedSecondMoment gate := by
  rintro ⟨M,h⟩
  obtain ⟨N,hn,hh⟩ := ((Filter.eventually_ge_atTop 3).and
    ((moment_diverges (q := 1) (Or.inl rfl) (fun _ => 0)).eventually
      (Filter.eventually_gt_atTop M))).exists
  exact (not_lt.mpr (h N hn 0).1) hh

theorem insufficiency :
    ∃ s : PhysicalSolitonLocalizationGate,
      (∀ N, 3 ≤ N → ∀ t, scaledEnergy N (s.sol N t) = 2) ∧
      FlatSourceFree s ∧ ¬ BoundedSecondMoment s :=
  ⟨gate,fun _ hn t => orbit_energy hn t,flat_source_free,second_moment_unbounded⟩

/-- Otwarty filtr na bezźródłowy kontrprzykład. Wymaga jednego ograniczenia
drugiego momentu dla obu gatunków na wszystkich siatkach N ≥ 3 i w każdym czasie
oraz zaprzeczenia `FlatSourceFree`. Wiązanie dynamiczne, stabilność i kontrola
obserwabli przy zagęszczaniu siatki pozostają osobnymi problemami. -/
structure LocalizationCandidate extends PhysicalSolitonLocalizationGate where
  regular_matter : BoundedSecondMoment toPhysicalSolitonLocalizationGate
  interacts : ¬ FlatSourceFree toPhysicalSolitonLocalizationGate

end SeedCore.L6_LocalizationCriterion
end

/-! ## Bezźródłowy świadek z małymi łączami -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.L6_LocalizationCriterion
open SeedCore.L6_StandingModes.Standing

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2

open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open Topology
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open Real (pi sin cos)

theorem reduced_flat : FlatSourceFree reducedGate := by
  intro N hn t
  refine ⟨rfl,?_,shift_source N t,?_⟩
  · exact funext fun a => funext fun b => funext (shift_flat _ a b)
  · intro x
    change diracDensity (shifted N 1 t x) = diracDensity (shifted N (-1) t x)
    rw [shift_density,shift_density]
    exact (flat_source_free N hn t).2.2.2 x

theorem reduced_unbounded : ¬ BoundedSecondMoment reducedGate := by
  rintro ⟨M,h⟩
  apply second_moment_unbounded
  refine ⟨M,fun N hn t => ?_⟩
  have hu := h N hn t
  change moment2 N 1 (smallA N) (shifted N 1 t) ≤ M ∧
    moment2 N (-1) (smallA N) (shifted N (-1) t) ≤ M at hu
  rw [shift_moment (Or.inl rfl),shift_moment (Or.inr rfl)] at hu
  exact hu

theorem small_scale_insufficiency :
    ∃ s : PhysicalSolitonLocalizationGate, FlatSourceFree s ∧ ¬ BoundedSecondMoment s ∧
      (∀ N, 3 ≤ N → ∀ t, scaledEnergy N (s.sol N t) = 2) ∧
      (∀ N t a x, |(s.sol N t).2.1 a x| ≤ pi * meshH N) ∧
      (∀ j t, (s.sol (2*j) t).2.1 = 0) :=
  ⟨reducedGate,reduced_flat,reduced_unbounded,fun _ hn t => shift_total hn t,
   fun N _ => small_A_bound N,fun j _ => small_A_even j⟩

/-- Specyfikacja filtra bez postulowania, że ma świadka. -/
theorem candidate_iff :
    Nonempty LocalizationCandidate ↔
      ∃ s : PhysicalSolitonLocalizationGate, BoundedSecondMoment s ∧ ¬ FlatSourceFree s := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.toPhysicalSolitonLocalizationGate, s.regular_matter, s.interacts⟩
  · rintro ⟨s,hm,hf⟩
    exact ⟨⟨s,hm,hf⟩⟩

/-- Dla każdego kandydata już sam drugi moment dodatniego gatunku
oddziela go od fal stojących na wszystkich dostatecznie drobnych siatkach.
Czasy obu stanów można wybrać niezależnie. -/
theorem moment_separates (s : LocalizationCandidate) :
    ∀ᶠ N in Filter.atTop, ∀ t u : ℝ,
      moment2 N 1 (s.sol N t).2.1 (s.sol N t).1.1 <
      moment2 N 1 (smallA N) (shifted N 1 u) := by
  obtain ⟨M,hM⟩ := s.regular_matter
  have hq : UnitSign 1 := Or.inl rfl
  filter_upwards [Filter.eventually_ge_atTop 3,
    (moment_diverges hq (fun _ => 0)).eventually (Filter.eventually_gt_atTop M)] with N hn h
  intro t u
  rw [shift_moment hq, orbit_moment hn hq]
  rw [orbit_moment hn hq] at h
  exact lt_of_le_of_lt (hM N hn t).1 h

theorem candidate_excludes_standing (s : LocalizationCandidate) :
    ∀ᶠ N in Filter.atTop, ∀ t u : ℝ, s.sol N t ≠ reducedGate.sol N u := by
  filter_upwards [moment_separates s] with N h
  intro t u he
  have hh := h t u
  rw [he] at hh
  exact lt_irrefl _ hh

/-- Lemat rozdziela spełnienie starego wymogu i przejście filtra.
Nie rozstrzyga istnienia innych, oddziałujących trajektorii. -/
theorem strict_filter :
    ∃ s : PhysicalSolitonLocalizationGate,
      (∀ c : LocalizationCandidate, c.toPhysicalSolitonLocalizationGate ≠ s) ∧
        FlatSourceFree s ∧ ¬ BoundedSecondMoment s := by
  refine ⟨reducedGate, ?_, reduced_flat, reduced_unbounded⟩
  intro c hc
  exact c.interacts (hc.symm ▸ reduced_flat)

end SeedCore.L6_LocalizationCriterion
end

namespace SeedCore.L6_LocalizationCriterion

/-! ## Audyt zależności -/

#print axioms FlatSourceFree
#print axioms flat_source_free
#print axioms BoundedSecondMoment
#print axioms second_moment_unbounded
#print axioms insufficiency
#print axioms LocalizationCandidate
#print axioms reduced_flat
#print axioms reduced_unbounded
#print axioms small_scale_insufficiency
#print axioms candidate_iff
#print axioms moment_separates
#print axioms candidate_excludes_standing
#print axioms strict_filter

end SeedCore.L6_LocalizationCriterion
