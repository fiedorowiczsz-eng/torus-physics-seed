import SeedCore.V5.Green.B8DeltaWeight
import SeedCore.V5.Green.B8DeltaPhysicalKernel
import SeedCore.V5.Green.B8DeltaModelInterpolation

/-!
The square of a displacement difference of the Coulomb kernel is
integrable on the full covering space. A single radial weight at each
of the two poles controls both the singularities and the tail.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real

namespace SeedCore.V5.B8Delta

variable {x y v : R3} {L B : ℝ}

theorem green_shift_one_side (hx : x ≠ 0) (hy : y ≠ 0) (hxy : ‖x‖ ≤ ‖y‖) :
    (green x - green y) ^ 2 ≤ 9 / (16 * π ^ 2) * meshWeight ‖x - y‖ x := by
  have hp := norm_pos_iff.mpr hx
  have hq := norm_pos_iff.mpr hy
  have hu : ‖x‖ + ‖x - y‖ ≤ 3 * ‖y‖ := by linarith [norm_sub_le x y]
  have hv : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
  have he : green x - green y ≤ 3 * ‖x - y‖ / (4 * π * ‖x‖ * (‖x‖ + ‖x - y‖)) := by
    rw [show green x - green y = (‖y‖ - ‖x‖) / (4 * π * ‖x‖ * ‖y‖) by
      unfold green; field_simp]
    refine (div_le_div_of_nonneg_right hv (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 4 * π * ‖x‖ * ‖x - y‖ by positivity)]
  have hn : 0 ≤ green x - green y := sub_nonneg.mpr (one_div_le_one_div_of_le
    (by positivity : 0 < 4 * π * ‖x‖) (mul_le_mul_of_nonneg_left hxy (by positivity)))
  refine (pow_le_pow_left₀ hn he 2).trans_eq ?_
  unfold meshWeight
  field_simp
  ring

theorem green_shift_weight (hx : x ≠ 0) (hy : y ≠ 0) :
    (green x - green y) ^ 2 ≤ 9 / (16 * π ^ 2) *
      (meshWeight ‖x - y‖ x + meshWeight ‖x - y‖ y) := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact (green_shift_one_side hx hy h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (meshWeight_nonneg _ _)) (by positivity))
  · rw [sub_sq_comm, norm_sub_rev]
    exact (green_shift_one_side hy hx h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (meshWeight_nonneg _ _)) (by positivity))

theorem green_shift_square (v : R3) :
    Integrable (fun y ↦ (green (y + v) - green y) ^ 2) volume ∧
      (∫ y, (green (y + v) - green y) ^ 2) ≤ 9 / (2 * π) * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hh := norm_pos_iff.mpr hv
  let G := fun y ↦ (green (y + v) - green y) ^ 2
  let W := fun y ↦ 9 / (16 * π ^ 2) * (meshWeight ‖v‖ (y + v) + meshWeight ‖v‖ y)
  have he : ∀ᵐ y ∂volume, G y ≤ W y := by
    filter_upwards [volume.ae_ne (0 : R3), volume.ae_ne (-v)] with y hy hn
    have hu : y + v ≠ 0 := fun h ↦ hn (eq_neg_of_add_eq_zero_left h)
    simpa only [add_sub_cancel_left] using green_shift_weight hu hy
  have hi := integrable_meshWeight hh
  have hw : Integrable W volume := ((hi.comp_add_right v).add hi).const_mul _
  have hm : Measurable G := by unfold G green; fun_prop
  have hg : Integrable G volume := hw.mono' hm.aestronglyMeasurable (he.mono fun y hy ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G y from sq_nonneg _)]; exact hy)
  refine ⟨hg, (integral_mono_ae hg hw he).trans_eq ?_⟩
  unfold W
  rw [integral_const_mul, integral_add (hi.comp_add_right v) hi,
    integral_add_right_eq_self, integral_meshWeight hh]
  field_simp
  ring

theorem physicalKernel_shift (hL : 0 < L)
    (hu : ∀ x y, |unitRegular x - unitRegular y| ≤ B * ‖x - y‖)
    (hy : y ∈ periodCell L) (hv : ‖v‖ ≤ L / 8) :
    (physicalKernel L (y + v) - physicalKernel L y) ^ 2 ≤
      2 * (green (y + v) - green y) ^ 2 + 2 * (B * ‖v‖ / L ^ 2) ^ 2 := by
  have h₀ (a) : |y a| ≤ L / 2 := by
    have hi := mem_periodCell.mp hy a
    exact abs_le.mpr ⟨hi.1, hi.2.le⟩
  have h₁ (a) : |(y + v) a| < 3 * L / 4 := by
    have ha := (PiLp.norm_apply_le v a).trans hv
    rw [Real.norm_eq_abs] at ha
    rw [PiLp.add_apply]
    exact (abs_add_le _ _).trans_lt (by linarith [h₀ a])
  have he := mul_le_mul_of_nonneg_left (hu (L⁻¹ • (y + v)) (L⁻¹ • y)) (inv_pos.mpr hL).le
  rw [← smul_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
    show L⁻¹ * (B * (L⁻¹ * ‖v‖)) = B * ‖v‖ / L ^ 2 by ring] at he
  rw [physicalKernel_formula hL h₁, physicalKernel_formula hL (fun a ↦ by linarith [h₀ a]),
    add_sub_add_comm, ← mul_sub]
  rw [← abs_of_pos (inv_pos.mpr hL), ← abs_mul, abs_of_pos (inv_pos.mpr hL)] at he
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  nlinarith [sq_nonneg ((green (y + v) - green y) -
    L⁻¹ * (unitRegular (L⁻¹ • (y + v)) - unitRegular (L⁻¹ • y)))]

end SeedCore.V5.B8Delta
