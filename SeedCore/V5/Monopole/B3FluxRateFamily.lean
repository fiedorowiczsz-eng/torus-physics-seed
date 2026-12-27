import SeedCore.V5.Monopole.B3FluxRates
import SeedCore.V5.Monopole.B3FluxMonopole

/-!
# Dokładny wykładnik zaniku w rodzinie c A

Wszystkie koneksje rodziny mają B = O(r⁻²) i DΦ = O(r⁻¹). Wyliczenie granicy
r² ∑ ‖DᵢΦ‖² rozstrzyga, kiedy zanik gradientu jest szybszy niż 1/r.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail
open SeedCore.L5_UnifiedEYMHPlebanski SeedCore.L5_BPSIntegralAndRNAsymptotics
open Filter Topology MeasureTheory Real

theorem family_coulombBound (c : ℝ) : CoulombBound (family c) := by
  let K := 2 * (c ^ 2 + (c * (1 - c)) ^ 2)
  have ht := (volumeDensity_atTop.comp (tendsto_norm_cocompact_atTop (E := Space))).const_mul K
  rw [mul_one] at ht
  refine ⟨√(K + 1), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one K))] with x hx
  intro i
  have he : ‖spatialMagnetic (family c) i x‖ ^ 2 ≤ magneticSquare (family c) x :=
    Finset.single_le_sum (f := fun j => ‖spatialMagnetic (family c) j x‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ _)
  apply Real.le_sqrt_of_sq_le
  calc
    _ = ‖x‖ ^ 4 * ‖spatialMagnetic (family c) i x‖ ^ 2 := by ring
    _ ≤ ‖x‖ ^ 4 * (K * volumeDensity ‖x‖) :=
      mul_le_mul_of_nonneg_left (he.trans (family_magnetic_bound c x)) (by positivity)
    _ = K * (‖x‖ ^ 4 * volumeDensity ‖x‖) := mul_left_comm _ _ _
    _ ≤ K + 1 := hx.le

/-- Suma kwadratów pochodnych w skali promienia. -/
def scaledGradientSquare (p : SpatialFields) (x : Space) :=
  ∑ i : Fin 3, (‖x‖ * ‖spatialGradient p i x‖) ^ 2

theorem gradientDecay_iff (p : SpatialFields) :
    GradientDecay p ↔ Tendsto (scaledGradientSquare p) (cocompact Space) (𝓝 0) := by
  constructor
  · intro h
    have hs := tendsto_finsetSum (s := Finset.univ)
      (f := fun i x => (‖x‖ * ‖spatialGradient p i x‖) ^ 2)
      (fun i _ => (h i).pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hs
    exact hs
  · intro h i
    have ht := h.sqrt
    rw [Real.sqrt_zero] at ht
    apply squeeze_zero (fun _ => by positivity) _ ht
    intro x
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => (‖x‖ * ‖spatialGradient p j x‖) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

private theorem scaled_slope_tendsto :
    Tendsto (fun r : ℝ => r ^ 2 * higgsSlope r ^ 2) atTop (𝓝 0) := by
  have ht := volumeDensity_atTop.div_atTop
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide))
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have he : r ^ 4 * volumeDensity r / r ^ 2 = r ^ 2 * volumeDensity r := by field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

/-- Natężenie gradientu po przemnożeniu przez promień, w kwadracie. -/
theorem family_scaled_gradient_limit (c : ℝ) :
    Tendsto (scaledGradientSquare (family c)) (cocompact Space) (𝓝 (2 * (1 - c) ^ 2)) := by
  have ht := (((((bpsW_atTop.const_mul c).const_add (1 - c)).mul bpsH_atTop).pow 2).const_mul
    2).add scaled_slope_tendsto
  rw [mul_zero, add_zero, mul_one, add_zero] at ht
  have hn := tendsto_norm_cocompact_atTop (E := Space)
  refine (ht.comp hn).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  simp only [Function.comp_apply, scaledGradientSquare, mul_pow, ← Finset.mul_sum,
    family_gradient_square, tangentialCoeff, regularW_eq hx.ne', bpsH_factor]
  ring

theorem family_gradientDecay_iff (c : ℝ) : GradientDecay (family c) ↔ c = 1 := by
  rw [gradientDecay_iff]
  constructor
  · intro h
    have he := tendsto_nhds_unique (family_scaled_gradient_limit c) h
    nlinarith
  · rintro rfl
    simpa using family_scaled_gradient_limit 1

theorem monopole_coulombBound : CoulombBound monopole := family_one ▸ family_coulombBound 1

theorem monopole_gradient_rate : GradientDecay monopole :=
  family_one ▸ (family_gradientDecay_iff 1).mpr rfl

/-- Druga droga analityczna do sektora, przez potęgowe oszacowania prądów. -/
theorem monopole_sector_from_rates : FluxSector 1 monopole := by
  refine ⟨monopole_regular, monopole_finite, spatialFlux_tendsto_of_rates monopole_regular
    monopole_vacuum monopole_coulombBound monopole_gradient_rate ?_⟩
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR =>
    (monopole_degree hR).symm)

/-- Ograniczony, lecz nieznikający gradient po przemnożeniu przez r,
nawet przy kulombowskim ograniczeniu krzywizny. -/
theorem critical_rate_counterexample :
    CoulombBound (family (1 / 2)) ∧ ¬ GradientDecay (family (1 / 2)) ∧
    Tendsto (scaledGradientSquare (family (1 / 2))) (cocompact Space) (𝓝 (1 / 2)) ∧
    Tendsto (spatialFlux (family (1 / 2))) atTop (𝓝 (3 / 4)) := by
  refine ⟨family_coulombBound _, ?_, ?_, ?_⟩
  · rw [family_gradientDecay_iff]
    norm_num
  · convert family_scaled_gradient_limit (1 / 2) using 2
    norm_num
  · convert family_flux_limit (1 / 2) using 2
    norm_num

end SeedCore.V5.B3Flux
