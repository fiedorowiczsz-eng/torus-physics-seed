import SeedCore.V5.Green.B8DeltaAxisIdentity
import SeedCore.V5.Green.B8DeltaAffineStability

/-!
The continuous Poisson solution acts at every point by the translated
Riesz representative. Its scalar increments and its midpoint defect
therefore have exact witnesses in the volume L² unit sphere.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real InnerProductSpace

namespace SeedCore.V5.B8Delta

variable {L : ℝ}

def kernelVector (hL : 0 < L) := (memLp_torusGreen_two hL).toLp (torusGreen L)

theorem kernelVector_ae (hL : 0 < L) :
    ⇑(kernelVector hL) =ᵐ[volume.restrict (periodCell L)] physicalKernel L :=
  (memLp_torusGreen_two hL).coeFn_toLp.trans (physicalKernel_ae hL).symm

theorem kernelVector_translate_ae (hL : 0 < L) (v : R3) :
    ⇑(periodTranslate hL v (kernelVector hL)) =ᵐ[volume.restrict (periodCell L)]
      (fun y ↦ physicalKernel L (y + v)) := by
  refine (Lp.coeFn_compMeasurePreserving _ (periodMove_preserving hL v)).trans ?_
  filter_upwards [(periodMove_preserving hL v).quasiMeasurePreserving.ae (kernelVector_ae hL)]
    with y hy
  exact hy.trans ((physicalKernel_periodic hL).wrap_eq _)

theorem periodL2_norm_sq (z : periodL2 L) :
    ‖z‖ ^ 2 = ∫ y in periodCell L, z y ^ 2 := by
  have he := periodPair_norm_sq (Lp.memLp z)
  rwa [Lp.toLp_coeFn] at he

theorem periodTranslate_inner (hL : 0 < L) (v : R3) (z w : periodL2 L) :
    inner ℝ z (periodTranslate hL v w) = inner ℝ (periodTranslate hL (-v) z) w := by
  have he := (periodTranslate hL v).inner_map_map (periodTranslate hL (-v) z) w
  rw [periodTranslate_add, add_neg_cancel, periodTranslate_zero] at he
  exact he

theorem torusInverseL2_read (hL : 0 < L) (z : periodL2 L) (x : R3) :
    torusInverseL2 hL z x = inner ℝ (kernelVector hL) (periodTranslate hL x z) := rfl

theorem torusInverseL2_difference (hL : 0 < L) (z : periodL2 L) (x v : R3) :
    torusInverseL2 hL z (x + v) - torusInverseL2 hL z x =
      inner ℝ (periodTranslate hL (-v) (kernelVector hL) - kernelVector hL)
        (periodTranslate hL x z) := by
  rw [torusInverseL2_read, torusInverseL2_read, add_comm x, ← periodTranslate_add,
    periodTranslate_inner hL v, inner_sub_left]

def midpointDefect (f : R3 → ℝ) (x v : R3) := (f x - f (x + v)) + (f x - f (x - v))

theorem torusInverseL2_midpoint (hL : 0 < L) (z : periodL2 L) (x v : R3) :
    midpointDefect (torusInverseL2 hL z) x v =
      inner ℝ (translateLap hL v (kernelVector hL)) (periodTranslate hL x z) := by
  have he := torusInverseL2_difference hL z x v
  have hf := torusInverseL2_difference hL z x (-v)
  rw [← sub_eq_add_neg, neg_neg, inner_sub_left] at hf
  rw [inner_sub_left] at he
  rw [midpointDefect, translateLap, inner_add_left, inner_sub_left, inner_sub_left]
  linarith

theorem torusInverseL2_midpoint_witness (hL : 0 < L) (x v : R3)
    (hp : 0 < ‖translateLap hL v (kernelVector hL)‖) :
    ∃ z : periodL2 L, ‖z‖ = 1 ∧
      midpointDefect (torusInverseL2 hL z) x v = ‖translateLap hL v (kernelVector hL)‖ := by
  let w := translateLap hL v (kernelVector hL)
  refine ⟨periodTranslate hL (-x) (‖w‖⁻¹ • w), ?_, ?_⟩
  · have hh : 0 < ‖w‖ := hp
    rw [LinearIsometry.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ hh.ne']
  · rw [torusInverseL2_midpoint, periodTranslate_add, add_neg_cancel, periodTranslate_zero]
    change inner ℝ w (‖w‖⁻¹ • w) = ‖w‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne']

end SeedCore.V5.B8Delta
