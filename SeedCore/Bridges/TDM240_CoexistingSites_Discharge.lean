import SeedCore.Spine
import Leaves.M12_ConditionalFieldProbe
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SeedCore.Bridges.TDM240_CoexistingSites_Discharge — Model TDM-240 i wyładowanie bramki `CoexistingSitesGate`

Formalizuje konstruktywny model multipleksowania czasowego (`Time-Division Multiplexing 240`):
1. Pojedynczy sekwencyjny strumień Ziarna `stream : ℕ → L0_Seed.SeedPair` jest grupowany
   w makro-ramki po `240` kolejnych taktów.
2. Kanoniczna bijekcja `L2_Memory240.chart240` przydziela każdemu węzłowi siatki 3D `Box240`
   dokładnie jedną szczelinę czasową `Fin 240` w ramce.
3. Importuje bezpośrednio `Leaves.M12_ConditionalFieldProbe` i przekazuje jego warunkowe
   twierdzenia przez `Gates.dischargeDepGate` po podaniu świadka `tdm240CoexistingSitesWitness`,
   tworząc twardą krawędź `.olean` `TDM240_CoexistingSites_Discharge → M12_ConditionalFieldProbe → SeedCore`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.Bridges.TDM240_CoexistingSites_Discharge

open SeedCore

/-- Przydział szczeliny czasowej `Fin 240` dla każdego adresu 3D `Box240` przez kartę `chart240`. -/
def slot240Equiv : L2_Memory240.Box240 ≃ Fin 240 :=
  L2_Memory240.chart240.trans (Fintype.equivFinOfCardEq L2_Memory240.card_place240)

/-- Odczyt `k`-tej makro-ramki 240 taktów z pojedynczego sekwencyjnego strumienia Ziarna. -/
def sampleSeedStreamFrame (stream : ℕ → L0_Seed.SeedPair) (frameIdx : ℕ) :
    Fin 240 → L0_Seed.SeedPair :=
  fun slot => stream (240 * frameIdx + slot.val)

/-- **Konstruktywny świadek TDM-240 dla bramki `CoexistingSitesGate`:**
240 współistniejących miejsc przestrzeni wynika z 240 szczelin czasowych pojedynczego strumienia. -/
def tdm240CoexistingSitesWitness : Gates.CoexistingSitesGate where
  fieldConfig := Fin 240 → L0_Seed.SeedPair
  readSite frame x := frame (slot240Equiv x)
  evolveField ω frame slot := L0_Seed.Q ω (frame slot)
  site_step_preserves_norm ω frame x := L0_Seed.Q_preserves_normSq ω (frame (slot240Equiv x))
  independent_local_excitation x y hxy := by
    classical
    refine ⟨fun s => if s = slot240Equiv x then (1, 0) else (0, 0), ?_, ?_⟩
    · simp [L0_Seed.normSq]
    · have hne : slot240Equiv y ≠ slot240Equiv x := slot240Equiv.injective.ne hxy.symm
      simp [hne, L0_Seed.normSq]

/-- **Bezwarunkowe zachowanie normy ramki TDM-240 (bezpośrednie wyładowanie `M12_ConditionalFieldProbe`):**
w sygnaturze nie ma już otwartego gniazda `CoexistingSitesGate`, a w ciele `.olean` widnieje
bezpośrednie wywołanie `M12_ConditionalFieldProbe.m12_total_field_norm_conserved`. -/
theorem tdm240_discharges_m12_frame_norm (ω : ℝ) (stream : ℕ → L0_Seed.SeedPair) (k : ℕ) :
    (∑ x : L2_Memory240.Box240,
      L0_Seed.normSq (L0_Seed.Q ω (sampleSeedStreamFrame stream k (slot240Equiv x)))) =
    ∑ x : L2_Memory240.Box240,
      L0_Seed.normSq (sampleSeedStreamFrame stream k (slot240Equiv x)) := by
  have hDischarged := Gates.dischargeDepGate
    (Target := fun (G : Gates.CoexistingSitesGate) => ∀ (ψ : G.fieldConfig),
      Leaves.M12_ConditionalFieldProbe.totalFieldNormSq G (G.evolveField ω ψ) =
        Leaves.M12_ConditionalFieldProbe.totalFieldNormSq G ψ)
    tdm240CoexistingSitesWitness
    (fun G ψ => Leaves.M12_ConditionalFieldProbe.m12_total_field_norm_conserved G ω ψ)
  simpa [Leaves.M12_ConditionalFieldProbe.totalFieldNormSq, tdm240CoexistingSitesWitness] using
    hDischarged (sampleSeedStreamFrame stream k)

/-- **Bezwarunkowy kontrast lokalny TDM-240 (bezpośrednie wyładowanie `M12_ConditionalFieldProbe`):**
wyładowuje `M12_ConditionalFieldProbe.m12_localized_site_contrast_exists` jednym krokiem
`Gates.dischargeDepGate` bez otwartej bramki w sygnaturze. -/
theorem tdm240_discharges_m12_site_contrast :
    ∃ (x y : L2_Memory240.Box240) (frame : Fin 240 → L0_Seed.SeedPair),
      L2_Memory240.locate240 x ≠ L2_Memory240.locate240 y ∧
      L0_Seed.normSq (frame (slot240Equiv x)) = 1 ∧
      L0_Seed.normSq (frame (slot240Equiv y)) = 0 :=
  Gates.dischargeDepGate
    (Target := fun (G : Gates.CoexistingSitesGate) =>
      ∃ (x y : L2_Memory240.Box240) (ψ : G.fieldConfig),
        L2_Memory240.locate240 x ≠ L2_Memory240.locate240 y ∧
        L0_Seed.normSq (G.readSite ψ x) = 1 ∧
        L0_Seed.normSq (G.readSite ψ y) = 0)
    tdm240CoexistingSitesWitness
    Leaves.M12_ConditionalFieldProbe.m12_localized_site_contrast_exists

end SeedCore.Bridges.TDM240_CoexistingSites_Discharge
