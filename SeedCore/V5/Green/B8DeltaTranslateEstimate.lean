import SeedCore.V5.Green.B8DeltaAxisAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Taylor bounds in the volume norm. The symmetric first moment vanishes,
so one box average and also two successive averages are second order.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f : R3 → ℝ}

theorem periodTranslate_difference (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 1 f)
    (v : R3) (t : ℝ) :
    ‖periodTranslate hL (t • v) (periodClass L hf.continuous) - periodClass L hf.continuous‖ ≤
      ‖periodClass L (along_continuous hf v)‖ * |t| := by
  have he := periodTranslate_segment hL hp hf v 0 t
  rw [zero_smul, periodTranslate_zero] at he
  rw [← he]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖periodClass L (along_continuous hf v)‖)
    (fun _ _ ↦ (LinearIsometry.norm_map _ _).le)).trans_eq (by rw [sub_zero])

theorem periodTranslate_remainder (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f)
    (v : R3) (t : ℝ) :
    ‖periodTranslate hL (t • v) (periodClass L hf.continuous) - periodClass L hf.continuous -
      t • periodClass L (along_contDiff hf v).continuous‖ ≤
        ‖periodClass L (along_continuous (along_contDiff hf v) v)‖ * t ^ 2 := by
  let d := periodClass L (along_contDiff hf v).continuous
  let M := ‖periodClass L (along_continuous (along_contDiff hf v) v)‖
  have he := periodTranslate_segment hL hp (hf.of_le (by norm_num)) v 0 t
  rw [zero_smul, periodTranslate_zero] at he
  have hc : (∫ _s : ℝ in (0 : ℝ)..t, d) = t • d := by rw [intervalIntegral.integral_const, sub_zero]
  change ‖_ - t • d‖ ≤ M * t ^ 2
  rw [← he, ← hc, ← intervalIntegral.integral_sub
    ((periodTranslate_line hL d v).intervalIntegrable _ _) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * |t|) ?_).trans_eq ?_
  · intro s hs
    have hu : |s| ≤ |t| := by
      rw [mem_uIoc] at hs
      rcases hs with hs | hs
      · rw [abs_of_pos hs.1, abs_of_pos (hs.1.trans_le hs.2)]
        exact hs.2
      · rw [abs_of_nonpos hs.2, abs_of_neg (hs.1.trans_le hs.2)]
        exact neg_le_neg hs.1.le
    exact (periodTranslate_difference hL (hp.along_deriv v) (along_contDiff hf v) v s).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  · rw [sub_zero, mul_assoc, ← sq, sq_abs]

theorem axisAverage_error (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f) (v : R3) :
    ‖axisAverage hL v (periodClass L hf.continuous) - periodClass L hf.continuous‖ ≤
      ‖periodClass L (along_continuous (along_contDiff hf v) v)‖ / 4 := by
  let d := periodClass L (along_contDiff hf v).continuous
  let u := periodClass L hf.continuous
  let M := ‖periodClass L (along_continuous (along_contDiff hf v) v)‖
  have hr : axisAverage hL v u - u =
      ∫ t : ℝ in -(1/2)..1/2, periodTranslate hL (t • v) u - u - t • d := by
    have hc := periodTranslate_line hL u v
    have hd : Continuous (fun t : ℝ ↦ t • d) := continuous_id.smul continuous_const
    have he : Continuous (fun t : ℝ ↦ periodTranslate hL (t • v) u - u) :=
      hc.sub continuous_const
    rw [intervalIntegral.integral_sub (he.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _), intervalIntegral.integral_smul_const, integral_id,
      intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, axisAverage_apply]
    norm_num
  rw [hr]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M / 4) ?_).trans_eq ?_
  · intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have hu : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    exact (periodTranslate_remainder hL hp hf v t).trans
      ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring))
  · norm_num [M]

theorem axisTent_error (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f) (v : R3) :
    ‖axisTent hL v (periodClass L hf.continuous) - periodClass L hf.continuous‖ ≤
      ‖periodClass L (along_continuous (along_contDiff hf v) v)‖ / 2 := by
  let u := periodClass L hf.continuous
  let A := axisAverage hL v
  refine (norm_sub_le_norm_sub_add_norm_sub (A (A u)) (A u) u).trans ?_
  rw [← map_sub]
  have he := axisAverage_error hL hp hf v
  have hu := add_le_add ((axisAverage_bound hL v _).trans he) he
  exact hu.trans_eq (by ring)

end SeedCore.V5.B8Delta
