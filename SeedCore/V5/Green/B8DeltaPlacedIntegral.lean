import SeedCore.V5.Green.B8DeltaPlacedProfile
import SeedCore.V5.Green.B8DeltaPlacedBound

/-!
Quantitative approximation of both infinite error profiles. In lattice
units the change in the squared norm is bounded by a constant times 1/N.
The same upper bound holds for the squared L² norm of the difference.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter

namespace SeedCore.V5.B8Delta

theorem placedError_squared_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin 2, ∀ k : ℕ, 8 ≤ width k → ∀ x : R3, x ≠ 0 →
      |‖placedError d k 1 x‖ ^ 2 - ‖infiniteError d x‖ ^ 2| +
        ‖placedError d k 1 x - infiniteError d x‖ ^ 2 ≤ C / width k ^ 2 * meshWeight (width k) x := by
  obtain ⟨A, ha, hA⟩ := placedError_profile_bound
  obtain ⟨B, hb, hB⟩ := infiniteError_radial_bound
  exact ⟨2 * A * (A + B), by positivity, fun d k hk x hx ↦
    squared_change_bound (width_pos k) hx (hA d k hk x) (hB d x)⟩

theorem placedDistance_unit_squared_rate :
    ∃ D : ℝ, 0 < D ∧ ∀ d : Fin 2, ∀ k : ℕ, 8 ≤ width k →
      Integrable (fun x ↦ ‖placedError d k 1 x‖ ^ 2) volume ∧
      |placedDistance d k 1 ^ 2 - errorCoefficient d ^ 2| ≤ D / width k ∧
      (∫ x, ‖placedError d k 1 x - infiniteError d x‖ ^ 2) ≤ D / width k := by
  obtain ⟨C, hc, hC⟩ := placedError_squared_majorant
  refine ⟨C * (4 * π), by positivity, ?_⟩
  intro d k hk
  let f := fun x ↦ ‖placedError d k 1 x‖ ^ 2
  let g := fun x ↦ ‖infiniteError d x‖ ^ 2
  let w := fun x ↦ C / width k ^ 2 * meshWeight (width k) x
  have hp := width_pos k
  have hw : Integrable w volume := (integrable_meshWeight hp).const_mul _
  have hv : (∫ x, w x) = C * (4 * π) / width k := by
    unfold w
    rw [integral_const_mul, integral_meshWeight hp]
    field_simp
  have hm : Measurable f := (placedError_measurable d hk).norm.pow_const _
  have hg : Integrable g volume := (infiniteError_memLp d).norm.integrable_sq
  have hb : ∀ᵐ x ∂volume, ‖f x - g x‖ ≤ w x := by
    filter_upwards [volume.ae_ne (0 : R3)] with x hx
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hC d k hk x hx)
  have he : Integrable (fun x ↦ f x - g x) volume :=
    hw.mono' (hm.aestronglyMeasurable.sub hg.aestronglyMeasurable) hb
  have hf : Integrable f volume := by
    have hu := he.add hg
    rwa [show (fun x ↦ f x - g x) + g = f by
      funext y
      rw [Pi.add_apply, sub_add_cancel]] at hu
  refine ⟨hf, ?_, ?_⟩
  · have hu := norm_integral_le_of_norm_le hw hb
    rw [integral_sub hf hg, Real.norm_eq_abs, hv] at hu
    rw [placedDistance, errorCoefficient, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)),
      Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]
    exact hu
  · rw [← hv]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hw ?_
    filter_upwards [volume.ae_ne (0 : R3)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hC d k hk x hx)

end SeedCore.V5.B8Delta
