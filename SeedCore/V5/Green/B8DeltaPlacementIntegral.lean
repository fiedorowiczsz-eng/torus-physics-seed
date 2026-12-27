import SeedCore.V5.Green.B8DeltaPlacement

/-!
The comparison is strict on an open subset of the central cell.
Averaging over the reflection therefore gives a strict inequality
between the integrated squared errors. Integrability of the smaller
error follows from the same comparison.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter Metric

namespace SeedCore.V5.B8Delta

variable {a : Fin 3} {b x : R3}

def cornerWitness : R3 := WithLp.toLp 2 fun _ ↦ -(1 / 4)

theorem cornerWitness_bounds (hx : x ∈ ball cornerWitness (1 / 8)) (i : Fin 3) :
    -(1 / 2) < x i ∧ x i < 0 := by
  rw [mem_ball, dist_eq_norm] at hx
  have he := (PiLp.norm_apply_le (x - cornerWitness) i).trans_lt hx
  rw [Real.norm_eq_abs, PiLp.sub_apply, abs_lt, show cornerWitness i = -(1 / 4) from rfl] at he
  constructor <;> linarith

theorem pairedLoss_strict (hb : b a = 0) (hx : x ∈ ball cornerWitness (1 / 8)) :
    pairedLoss a b x < pairedLoss a (b + halfAxis a) x := by
  have h₀ : paritySite 0 x = 0 := by
    funext i
    rw [paritySite_centered, Pi.zero_apply, Int.floor_eq_iff, Int.cast_zero]
    constructor <;> linarith [cornerWitness_bounds hx i]
  have h₁ : paritySite 0 (bisect a x) = integerAxis a := by
    funext i
    by_cases hi : i = a
    · subst i
      rw [paritySite_centered, bisect_same, integerAxis, ite_eq_left rfl,
        Int.floor_eq_iff, Int.cast_one]
      constructor <;> linarith [cornerWitness_bounds hx a]
    · rw [paritySite_centered, bisect_other hi, ← paritySite_centered, h₀, integerAxis,
        ite_eq_right hi, Pi.zero_apply]
  have hu := cornerWitness_bounds hx a
  have hn : x ≠ b := fun he ↦ hu.2.ne ((congrArg (fun y : R3 ↦ y a) he).trans hb)
  have he := green_bisect_lt hb (by linarith : x a < 1 / 4) hn
  rw [← sub_pos, pairedLoss_change hb, centeredSample, centeredSample, h₀, h₁,
    infiniteGreen_neighbor_drop]
  exact mul_pos (by norm_num) (sub_pos.mpr he)

theorem shiftedLoss_aestronglyMeasurable (b : R3) :
    AEStronglyMeasurable (shiftedLoss b) volume := by
  have hm : AEStronglyMeasurable centeredSample volume := by
    have hg : Measurable green := by unfold green; fun_prop
    have he : centeredSample = infiniteError 0 + green := by
      funext y
      rw [Pi.add_apply, infiniteError, sub_add_cancel, centeredSample]
    rw [he]
    exact (infiniteError_memLp 0).aestronglyMeasurable.add hg.aestronglyMeasurable
  have hg : Measurable (fun y ↦ green (y - b)) := by unfold green; fun_prop
  exact ((hm.sub hg.aestronglyMeasurable).norm.aemeasurable.pow_const _).aestronglyMeasurable

theorem pairedLoss_le_ae (hb : b a = 0) :
    pairedLoss a b ≤ᵐ[volume] pairedLoss a (b + halfAxis a) := by
  filter_upwards [volume.ae_ne b, volume.ae_ne (bisect a b)] with y hy hn
  refine pairedLoss_step hb hy fun he ↦ hn ?_
  rw [← he, bisect_bisect]

theorem pairedLoss_integrable (a : Fin 3) (hi : Integrable (shiftedLoss b) volume) :
    Integrable (pairedLoss a b) volume := by
  have he : pairedLoss a b = shiftedLoss b + shiftedLoss b ∘ bisect a := by
    funext y
    rw [pairedLoss, Pi.add_apply, Function.comp_apply]
  rw [he]
  have ht := (bisect_measure a).integrable_comp_of_integrable hi
  exact hi.add ht

theorem pairedLoss_integral (a : Fin 3) (hi : Integrable (shiftedLoss b) volume) :
    (∫ x, pairedLoss a b x) = 2 * ∫ x, shiftedLoss b x := by
  have ht := (bisect_measure a).integrable_comp_of_integrable hi
  rw [Function.comp_def] at ht
  rw [show pairedLoss a b = (fun x ↦ shiftedLoss b x + shiftedLoss b (bisect a x)) from rfl,
    integral_add hi ht, integral_bisect, two_mul]

theorem shiftedLoss_step (hb : b a = 0) (hi : Integrable (shiftedLoss (b + halfAxis a)) volume) :
    Integrable (shiftedLoss b) volume ∧
      (∫ x, shiftedLoss b x) < ∫ x, shiftedLoss (b + halfAxis a) x := by
  have hg := pairedLoss_integrable a hi
  have hf : Integrable (shiftedLoss b) volume := by
    refine hg.mono' (shiftedLoss_aestronglyMeasurable b) ?_
    filter_upwards [pairedLoss_le_ae hb] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold shiftedLoss; positivity : 0 ≤ shiftedLoss b y)]
    exact (le_add_of_nonneg_right (by unfold shiftedLoss; positivity :
      0 ≤ shiftedLoss b (bisect a y))).trans hy
  refine ⟨hf, ?_⟩
  have ht := pairedLoss_integrable a hf
  have he := (integral_pos_iff_support_of_nonneg_ae ((sub_nonneg_ae _ _).mpr
    (pairedLoss_le_ae hb)) (hg.sub ht)).mpr (by
      refine (measure_ball_pos volume cornerWitness (by norm_num : (0 : ℝ) < 1 / 8)).trans_le
        (measure_mono ?_)
      intro y hy
      exact (sub_pos.mpr (pairedLoss_strict hb hy)).ne')
  simp only [Pi.sub_apply, integral_sub hg ht, pairedLoss_integral a hi,
    pairedLoss_integral a hf] at he
  linarith

end SeedCore.V5.B8Delta
