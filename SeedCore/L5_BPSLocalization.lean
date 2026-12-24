import SeedCore.L5_BPSHedgehog
import SeedCore.L5_BPSMinimum3D
import SeedCore.L5_BPSConnection

/-!
# Stacjonarny monopol BPS w ℝ³

Moduł zbiera regularność, osadzenie w macierzach SEED, rzeczywiste równania
Bogomolnego i Yanga–Millsa–Higgsa, energię objętościową, strumień i lokalizację ilościową.
Rozwiązanie w płaskiej przestrzeni jest stacjonarne, z zerowym potencjałem Higgsa.
Osiąga globalne minimum w sektorze strumienia jeden. Jego rdzeń jest kulą
o najmniejszej możliwej objętości dla zadanej zawartości energii. Translacje
dają inne minimizatory i wykluczają jeden wspólny środek dla całej klasy.

Strumień 1 jest założeniem sektora w płaskim modelu Yanga–Millsa–Higgsa
przy λ = 0. Dowód nie kwantuje stopnia topologicznego i nie ustanawia
dynamicznego wiązania czystego dwugatunkowego `OneFlow`. Status
`PhysicalSolitonLocalizationGate` oraz `GateV2` pozostaje otwarty.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSLocalization
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D

open MeasureTheory Filter Topology Real
open scoped Matrix.Norms.L2Operator
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Rozbieżność pierwszego momentu dla rzeczywistej gęstości energii macierzy na ℝ³. -/
theorem fieldMass_first_moment_diverges :
    ¬ Integrable (fun x : Space => ‖x‖ * fieldMass x) := by
  intro hi
  rw [fieldMass_eq] at hi
  have h := (integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun r => r * (volumeDensity r / (4 * π)))).mp hi
  have ht : IntegrableOn
      (fun r : ℝ => (4 * π) * (r ^ 2 * (r * (volumeDensity r / (4 * π))))) (Set.Ioi 0) := by
    have hd : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [hd] at h
    exact Integrable.const_mul h (4 * π)
  apply radial_first_moment_diverges
  refine ht.congr_fun ?_ measurableSet_Ioi
  intro r _
  dsimp only
  rw [radialEnergy_factor]
  field_simp [Real.pi_ne_zero]

/-! ### Promień dokładny i deformacje skali -/

/-- Dla małych tolerancji wzór z wykładniczą poprawką działa wprost dla pola macierzowego. -/
theorem fieldMass_refined {ε R : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 2)
    (hR : refinedRadius ε ≤ R) :
    1 - ε ≤ (∫ x in Metric.ball (0 : Space) R, fieldMass x) ∧
    (∫ x in {x : Space | R < ‖x‖}, fieldMass x) ≤ ε := by
  have hp := ((show 0 < 1 / ε by positivity).trans (refinedRadius_lower hε hs)).le.trans hR
  have ht := refined_localization hε hs hR
  rw [core_energy hp, exterior_energy hp] at ht
  rw [fieldMass_eq, density3D_ball hp, density3D_exterior hp]
  exact ht

/-- Dokładny promień zawartości `1-ε` jest jednoznaczny i leży w jawnym przedziale. -/
theorem fieldMass_unique_radius {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 2) :
    ∃! R : ℝ, 1 / ε < R ∧ R ≤ refinedRadius ε ∧
      (∫ x in Metric.ball (0 : Space) R, fieldMass x) = 1 - ε := by
  obtain ⟨R, ⟨hR, he⟩, hu⟩ := unique_mass_radius hε (by linarith)
  obtain ⟨hl, hh⟩ := mass_radius_window hε hs hR he
  refine ⟨R, ⟨hl, hh, ?_⟩, ?_⟩
  · rw [fieldMass_ball hR, ← core_energy hR, he]
  · rintro r ⟨hr, _, hi⟩
    have hp : 0 ≤ r := (show 0 < 1 / ε by positivity).le.trans hr.le
    rw [fieldMass_ball hp] at hi
    exact hu r ⟨hp, by rw [core_energy hp, hi]⟩

/-- W rodzinie Derricka promień zawartości skaluje się przez `a`, a całkowita masa przez
`(a + 1/a)/2`. Dylatacje nie są przy tym uznawane za rozwiązania równań BPS. -/
theorem dilated_localization {a ε R : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hR : a * localizationRadius ε ≤ R) :
    (1 - ε) * scaleEnergy a ≤ ∫ r in (0 : ℝ)..R, dilatedEnergy a r := by
  have hr := (mul_pos ha (localizationRadius_pos hε)).le.trans hR
  have hq : localizationRadius ε ≤ R / a := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
  have ht := (quantitative_localization hε hq).1
  rw [core_energy (div_nonneg hr ha.le)] at ht
  have he : 0 ≤ scaleEnergy a := by
    rw [scaleEnergy_eq ha, SeedCore.L5_HiggsSelectionAndDerrickScale.Derrick.E]
    positivity
  rw [dilated_core_energy ha hr, mul_comm (scaleEnergy a)]
  exact mul_le_mul_of_nonneg_right ht he

/-! ### Wynik zbiorczy -/

/-- Stacjonarny monopol BPS jest analityczny, wysyca równanie Bogomolnego,
ma jednostkową masę i spełnia ilościową lokalizację w kulach euklidesowych. -/
theorem stationary_localization :
    (∀ x : Space, AnalyticAt ℝ hedgehog x) ∧
    (∀ i : Fin 3, ∀ x : Space, AnalyticAt ℝ (connection i) x) ∧
    (∀ i : Fin 3, ∀ x : Space, magneticField i x = covariantHiggs i x) ∧
    Integrable fieldMass ∧ (∫ x : Space, fieldMass x) = 1 ∧
    ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, localizationRadius ε ≤ R →
      1 - ε ≤ (∫ x in Metric.ball (0 : Space) R, fieldMass x) ∧
      (∫ x in {x : Space | R < ‖x‖}, fieldMass x) ≤ ε :=
  ⟨hedgehog_analytic, connection_analytic, bogomolny_3D, fieldMass_total.1,
    fieldMass_total.2, fun _ hε _ hR => fieldMass_localization hε hR⟩

/-- Zestawienie obu równań drugiego rzędu dla tej samej jawnej konfiguracji.
`Y = (i/2) Φ` jest tu zapisane w antyhermitowskiej bazie koneksji. -/
theorem stationary_second_order (x : Space) :
    (∑ i : Fin 3, gaugeDeriv i (gaugeDeriv i adjointHiggs) x) = 0 ∧
    ∀ i : Fin 3, (∑ j : Fin 3, gaugeDeriv j (curvature j i) x) =
      adjointHiggs x * gaugeDeriv i adjointHiggs x - gaugeDeriv i adjointHiggs x * adjointHiggs x :=
  ⟨higgs_equation_3D x, fun i => yangMills_equation_3D i x⟩

/-- Wszyscy radialni konkurenci osiągający masę jeden mają dokładnie ten sam
optymalny promień zawartości, bez założenia ich ciągłości w początku. -/
theorem radial_minimizer_threshold {lam : ℝ} {w h : ℝ → ℝ} (ha : Admissible lam w h)
    (he : profileEnergy lam w h = 1) {ε R : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) (hR : 0 ≤ R) :
    massRadius ε ≤ R ↔ 1 - ε ≤ ∫ r in (0 : ℝ)..R, profileDensity lam w h r := by
  rw [minimizer_core_energy ha he hR, massRadius_le_iff hε hs hR, core_energy hR]

/-- Ta sama rzeczywista masa pola macierzowego jest minimum w sektorze
jednostkowego strumienia w ℝ³, również względem konkurentów nieradialnych. -/
theorem stationary_minimum :
    FluxSector 1 monopole ∧
    (∀ p : SpatialFields, FluxSector 1 p → (∫ x : Space, fieldMass x) ≤ spatialEnergy p) ∧
    ∀ p : SpatialFields, FluxSector 1 p → (spatialEnergy p = (∫ x : Space, fieldMass x) ↔
      ∀ i : Fin 3, ∀ x : Space, spatialMagnetic p i x = spatialGradient p i x) := by
  rw [fieldMass_total.2]
  exact ⟨monopole_flux_sector, fun p hp => monopole_spatialEnergy ▸ monopole_minimum_3D.2.2 p hp,
    fun _ hp => spatial_energy_eq_iff hp⟩

/-- Kula dokładnie wychwytuje żądaną frakcję energii i jest jedynym obszarem
o najmniejszej możliwej objętości z dokładnością do zbiorów miary zero. -/
theorem stationary_optimal_core {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) :
    let B := Metric.ball (0 : Space) (massRadius ε)
    (∫ x in B, fieldMass x) = 1 - ε ∧
    ∀ s : Set Space, MeasurableSet s → 1 - ε ≤ (∫ x in s, fieldMass x) →
      volume B ≤ volume s ∧ (volume s = volume B → s =ᵐ[volume] B) := by
  intro B
  exact ⟨massRadius_ball hε hs, fun _ hm he =>
    ⟨minimum_core_volume hε hs hm he, minimum_core_unique hε hs hm he⟩⟩

/-- Obie role skali rozróżnione na rzeczywistych polach. Mnożnik energii to
funkcja Derricka, a promień zawartości energii zmienia się dokładnie liniowo. -/
theorem stationary_derrick {a : ℝ} (ha : 0 < a) :
    FluxSector 1 (scaleFields a monopole) ∧
    spatialEnergy (scaleFields a monopole) =
      SeedCore.L5_HiggsSelectionAndDerrickScale.Derrick.E (1 / 2) (1 / 2) 0 a ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ R : ℝ, 0 ≤ R → (a * massRadius ε ≤ R ↔
      (1 - ε) * spatialEnergy (scaleFields a monopole) ≤
        ∫ x in Metric.ball (0 : Space) R, spatialMass (scaleFields a monopole) x) :=
  ⟨scaled_monopole_sector ha, (scaled_monopole_energy ha).trans (scaleEnergy_eq ha),
    fun _ hε hs _ hR => scaled_monopole_threshold ha hε hs hR⟩

end SeedCore.L5_BPSLocalization
end

namespace SeedCore.L5_BPSLocalization

/-! ## Audyt zależności -/

#print axioms fieldMass_first_moment_diverges
#print axioms fieldMass_refined
#print axioms fieldMass_unique_radius
#print axioms dilated_localization
#print axioms stationary_localization
#print axioms stationary_second_order
#print axioms radial_minimizer_threshold
#print axioms stationary_minimum
#print axioms stationary_optimal_core
#print axioms stationary_derrick

end SeedCore.L5_BPSLocalization
