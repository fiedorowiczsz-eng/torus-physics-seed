import SeedCore.V5.Green.B8DeltaElectric
import SeedCore.V5.Green.B8DeltaLp

/-!
Sharp local integrability of the vector-valued three-dimensional
electric field, including the endpoint obstruction for every finite
interpolation with bounded support.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Real
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {p : ℝ≥0∞} {R : ℝ} {S : Set R3}

theorem coulombField_norm_green (x : R3) :
    ‖coulombField x‖ = 4 * π * green x ^ 2 := by
  by_cases hx : x = 0
  · simp [hx, coulombField, green]
  rw [coulombField_norm, green]
  field_simp

theorem coulombField_power (x : R3) (q : ℝ) :
    ‖coulombField x‖ ^ q = (4 * π) ^ q * green x ^ (2 * q) := by
  rw [coulombField_norm_green, Real.mul_rpow (by positivity) (sq_nonneg _),
    Real.rpow_mul (green_nonneg x), Real.rpow_two]

theorem memLp_coulombField_iff (μ : Measure R3) (hp : p ≠ 0) (ht : p ≠ ∞) :
    MemLp coulombField p μ ↔ Integrable (fun x ↦ green x ^ (2 * p.toReal)) μ := by
  have hm : AEStronglyMeasurable coulombField μ := coulombField_measurable.aestronglyMeasurable
  rw [← memLp_norm_rpow_iff (p := p) hm hp ht, ENNReal.div_self hp ht, memLp_one_iff_integrable]
  simp_rw [coulombField_power]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)) _

theorem memLp_coulombField_ball_iff (hR : 0 < R) (hp : p ≠ 0) (ht : p ≠ ∞) :
    MemLp coulombField p (volume.restrict (ball (0 : R3) R)) ↔ p.toReal < 3 / 2 := by
  refine ((memLp_coulombField_iff _ hp ht).trans (green_power_integrableOn_ball_iff hR _)).trans ?_
  constructor <;> intro he <;> linarith

theorem memLp_coulombField_compact (hS : IsCompact S) (hp : p ≠ 0) (ht : p ≠ ∞)
    (hq : p.toReal < 3 / 2) : MemLp coulombField p (volume.restrict S) := by
  obtain ⟨r, hr, hu⟩ := hS.isBounded.exists_pos_norm_lt
  exact ((memLp_coulombField_ball_iff hr hp ht).mpr hq).mono_measure
    (Measure.restrict_mono (fun x hx ↦ mem_ball_zero_iff.mpr (hu x hx)) le_rfl)

theorem not_memLp_coulombField (hp : p ≠ 0) (ht : p ≠ ∞) : ¬ MemLp coulombField p volume :=
  fun hi ↦ green_power_not_integrable _ ((memLp_coulombField_iff volume hp ht).mp hi)

theorem memLp_field_difference_iff {u : R3 → R3} (hu : MemLp u p volume)
    (hR : 0 < R) (hp : p ≠ 0) (ht : p ≠ ∞) :
    MemLp (u - coulombField) p (volume.restrict (ball (0 : R3) R)) ↔ p.toReal < 3 / 2 := by
  rw [← memLp_coulombField_ball_iff hR hp ht]
  have hm := hu.restrict (ball (0 : R3) R)
  constructor
  · intro he
    simpa only [sub_sub_cancel] using hm.sub he
  · exact fun hg ↦ hm.sub hg

theorem integral_coulombField_norm_ball (hR : 0 < R) :
    (∫ x in ball (0 : R3) R, ‖coulombField x‖) = R := by
  simp_rw [coulombField_norm_green]
  rw [integral_const_mul, integral_green_square_ball hR]
  field_simp

end SeedCore.V5.B8Delta
