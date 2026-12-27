import SeedCore.V5.Monopole.B3FluxGeneral
import SeedCore.V5.Monopole.B3FluxEnergy

/-!
# B3.1 — sektor monopola ze stopnia i ostrość założeń

Wartość sektora wynika ze stopnia, regularności, całkowalności gęstości
i granicy normy. Skalowanie koneksji przy ustalonym Higgsie daje rodzinę
analitycznych kontrprzykładów dla wersji bez założenia energetycznego.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail
open SeedCore.L5_UnifiedEYMHPlebanski SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Sektor 1 z topologicznej całki na każdej dodatniej sferze. Dowód
nie potrzebuje wartości całkowitej masy ani granicy radialnego strumienia. -/
theorem monopole_sector_from_degree : FluxSector 1 monopole := by
  apply fluxSector_of_degree monopole_regular monopole_finite monopole_vacuum
  exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hR => monopole_degree hR

/-- Minimalność w klasie wyznaczonej przez stopień. Dla monopola energia
wynika z zerowania deficytu i z właśnie ustalonego sektora. -/
theorem minimum_from_degree :
    spatialEnergy monopole = 1 ∧
    ∀ p : SpatialFields, RegularFields p → Integrable (spatialMass p) → Vacuum p →
      (∀ᶠ R : ℝ in atTop, sphereDegree p R = 1) → spatialEnergy monopole ≤ spatialEnergy p := by
  have he := (spatial_energy_eq_iff monopole_sector_from_degree).mpr bogomolny_vector
  refine ⟨he, fun p hp hi hv hq => ?_⟩
  rw [he, ← abs_one (α := ℝ)]
  exact energy_ge_degree hp hi hv hq

/-- Strumień po zmianie siły koneksji, również w przypadkach o nieskończonej energii. -/
theorem family_flux_limit (c : ℝ) :
    Tendsto (spatialFlux (family c)) atTop (𝓝 (c * (2 - c))) := by
  have ht := (monopole_sector_from_degree.flux.const_mul c).add
    ((((bpsW_atTop.const_sub 1).pow 2).const_mul (c * (1 - c))).mul bpsH_atTop)
  rw [show c * 1 + c * (1 - c) * (1 - 0) ^ 2 * 1 = c * (2 - c) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (family_flux c hR).symm

/-- W tej rodzinie tylko pierwotna koneksja daje skończoną energię. -/
theorem family_finite_iff (c : ℝ) : Integrable (spatialMass (family c)) ↔ c = 1 := by
  constructor
  · intro hi
    by_contra hn
    exact family_infinite_of_ne_one hn hi
  · rintro rfl
    rw [family_one]
    exact monopole_finite

/-- Bez skończonej energii każda granica q ≤ 1 jest możliwa przy tym samym
analitycznym Higgsie stopnia 1 i zaniku wszystkich składowych DΦ. -/
theorem any_flux_below_one {q : ℝ} (hq : q ≤ 1) :
    ∃ c : ℝ, Vacuum (family c) ∧
      (∀ i, Tendsto (spatialGradient (family c) i) (cocompact Space) (𝓝 0)) ∧
      (∀ R : ℝ, 0 < R → sphereDegree (family c) R = 1) ∧
      Tendsto (spatialFlux (family c)) atTop (𝓝 q) := by
  let c := 1 - √(1 - q)
  have he : c * (2 - c) = q := by
    unfold c
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hq)]
  exact ⟨c, family_vacuum c, family_gradient_decay c, fun _ hR => family_degree c hR,
    he ▸ family_flux_limit c⟩

/-- Jawny kontrprzykład z granicą niecałkowitą. Zbieżność zachodzi w filtrze
przestrzennym, a więc także na każdym promieniu. -/
theorem half_connection_counterexample :
    ∃ p : SpatialFields,
      (∀ i x, AnalyticAt ℝ (p.gauge i) x) ∧ (∀ x, AnalyticAt ℝ p.higgs x) ∧
      RegularFields p ∧ Vacuum p ∧ Integrable (magneticSquare p) ∧
      (∀ i, Tendsto (spatialGradient p i) (cocompact Space) (𝓝 0)) ∧
      (∀ R : ℝ, 0 < R → sphereDegree p R = 1) ∧
      Tendsto (spatialFlux p) atTop (𝓝 (3 / 4)) ∧
      (¬ ∃ k : ℤ, Tendsto (spatialFlux p) atTop (𝓝 (k : ℝ))) ∧
      ¬ Integrable (spatialMass p) := by
  let c : ℝ := 1 / 2
  have ht : Tendsto (spatialFlux (family c)) atTop (𝓝 (3 / 4)) := by
    have he : c * (2 - c) = 3 / 4 := by norm_num [c]
    exact he ▸ family_flux_limit c
  refine ⟨family c, (family_analytic c).1, (family_analytic c).2, family_regular c,
    family_vacuum c, family_magnetic_finite c, family_gradient_decay c,
    fun _ hR => family_degree c hR, ht, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have he := tendsto_nhds_unique hk ht
    have hp : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have hu : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  · rw [family_finite_iff]
    norm_num [c]

end SeedCore.V5.B3Flux
