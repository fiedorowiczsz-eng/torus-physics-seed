import SeedCore.V5.Monopole.B3FluxBase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Skończoność energii monopola bez granicy członu brzegowego

Wystarcza ciągłość przy skończonych promieniach i oszacowanie ρ(r) ≤ 2/r⁴
dla dużych r. W szczególności nie obliczamy tu ani całkowitej masy,
ani strumienia, ani granicy wyrażenia radialnego na brzegu kuli.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail
open Filter Topology MeasureTheory Real

theorem radial_finite_by_tail :
    IntegrableOn (fun r : ℝ => r ^ 2 * volumeDensity r) (Set.Ioi 0) := by
  have hc : Continuous volumeDensity :=
    continuous_iff_continuousAt.mpr fun r => (volumeDensity_analytic r).continuousAt
  have hf : Continuous (fun r : ℝ => r ^ 2 * volumeDensity r) := by fun_prop
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (volumeDensity_atTop.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let b := max 1 a
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have hi := hf.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc (a := (0 : ℝ)) (b := b))
  have ht : IntegrableOn (fun r : ℝ => r ^ 2 * volumeDensity r) (Set.Ioi b) := by
    have hu := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hb
    refine (hu.const_mul 2).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    have hr' : b ≤ r := (show b < r from hr).le
    have hp := hb.trans_le hr'
    have hpos := (volumeDensity_bounds r).1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hp.le,
      Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = r ^ 4 * volumeDensity r := by ring
      _ ≤ 2 := (ha r ((le_max_right _ _).trans hr')).le
  apply (hi.union ht).mono_set
  intro r hr
  rcases le_or_gt r b with h | h
  · exact Or.inl ⟨(show 0 < r from hr).le, h⟩
  · exact Or.inr h

/-- Przejście do trójwymiarowej miary Lebesgue'a. -/
theorem density3D_finite_by_tail : Integrable density3D := by
  unfold density3D
  rw [integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun r => volumeDensity r / (4 * π))]
  have hi : IntegrableOn (fun r => r ^ 2 * volumeDensity r / (4 * π)) (Set.Ioi 0) :=
    Integrable.div_const radial_finite_by_tail _
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro r _
  simp [Space, smul_eq_mul, mul_div_assoc]

theorem monopole_finite : Integrable (spatialMass monopole) := by
  rw [monopole_spatialMass, fieldMass_eq]
  exact density3D_finite_by_tail

end SeedCore.V5.B3Flux
