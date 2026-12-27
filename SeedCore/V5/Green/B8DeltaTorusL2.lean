import SeedCore.V5.Green.B8DeltaTwoGridOperator
import SeedCore.V5.Green.B8DeltaPeriodDual
import SeedCore.V5.Green.B8DeltaTorusParts

/-!
The actual L² limit solves the periodic Poisson equation for every L²
density, with the volume mean removed. The test identities are equalities
of bounded functionals, extended from periodic C² data by Riesz duality.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian
open scoped BoundedContinuousFunction

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f ψ : R3 → ℝ}

theorem periodNormalized_pair (hL : 0 < L) (hf : IntegrableOn f (periodCell L) volume)
    (hc : Continuous ψ) :
    (∫ y in periodCell L, periodNormalized L f y * ψ y) =
      ∫ y in periodCell L, f y * periodNormalized L ψ y := by
  simp only [periodNormalized, Pi.sub_apply, sub_mul, mul_sub]
  rw [integral_sub (integrable_period_mul hf hc) ((periodCell_integrable hL hc).const_mul _),
    integral_sub (integrable_period_mul hf hc) (hf.mul_const _), integral_const_mul,
    integral_mul_const, periodMean, periodMean]
  ring

theorem torusInverseL2_integral_zero (hL : 0 < L) (u : periodL2 L) :
    (∫ x in periodCell L, torusInverseL2 hL u x) = 0 := by
  let S := (periodRead L (continuous_const (y := (1 : ℝ)))).comp (torusInverseL2 hL)
  have he : S = 0 := by
    refine periodDual_ext hL _ _ ?_
    intro φ hp hφ
    have hz := torusPotential_zero_mean hL hp hφ
    rw [periodMean, div_eq_zero_iff] at hz
    unfold S
    rw [ContinuousLinearMap.comp_apply, periodRead_integral,
      torusInverseL2_eq hL hp hφ.continuous]
    simp only [mul_one, zero_apply]
    exact hz.resolve_right (by positivity)
  have hv := DFunLike.congr_fun he u
  unfold S at hv
  rw [ContinuousLinearMap.comp_apply, periodRead_integral] at hv
  simpa only [mul_one, zero_apply] using hv

theorem torusInverseL2_test (hL : 0 < L) (hp : cubePeriodic L ψ) (hψ : ContDiff ℝ 2 ψ) :
    (periodRead L (laplacian_continuous hψ).neg).comp (torusInverseL2 hL) =
      periodPair (memLp_period_continuous L
        (show Continuous (periodNormalized L ψ) from hψ.continuous.sub continuous_const)) := by
  refine periodDual_ext hL _ _ ?_
  intro φ hq hφ
  have hc : Continuous (periodNormalized L ψ) := hψ.continuous.sub continuous_const
  have hd : ContDiff ℝ 2 (torusPotential L φ) := torusPotential_contDiff hL (n := 2) (by decide) hφ
  rw [ContinuousLinearMap.comp_apply, periodRead_integral, torusInverseL2_eq hL hq hφ.continuous,
    (periodPair_integral (memLp_period_continuous L hc) (memLp_period_continuous L hφ.continuous)).2]
  change (∫ y in periodCell L, torusPotential L φ y * (-(Δ ψ y))) = _
  rw [periodic_green_identity hL (torusPotential_periodic hL hq hφ.continuous) hp hd hψ]
  have he (y : R3) : -(Δ (torusPotential L φ) y) = periodNormalized L φ y :=
    congrFun (torusPotential_poisson hL hq hφ) y
  simp_rw [he]
  rw [periodNormalized_pair hL (periodCell_integrable hL hφ.continuous) hψ.continuous]
  simp only [mul_comm]

theorem torusInverseL2_weak (hL : 0 < L) (hf : MemLp f 2 (volume.restrict (periodCell L)))
    (hp : cubePeriodic L ψ) (hψ : ContDiff ℝ 2 ψ) :
    (∫ y in periodCell L, torusInverseL2 hL (hf.toLp f) y * (-(Δ ψ y))) =
      ∫ y in periodCell L, periodNormalized L f y * ψ y := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hc : Continuous (periodNormalized L ψ) := hψ.continuous.sub continuous_const
  have he := DFunLike.congr_fun (torusInverseL2_test hL hp hψ) (hf.toLp f)
  rw [ContinuousLinearMap.comp_apply, periodRead_integral,
    (periodPair_integral (memLp_period_continuous L hc) hf).2] at he
  rw [periodNormalized_pair hL (hf.integrable (by norm_num)) hψ.continuous]
  simpa only [Pi.neg_apply, mul_comm] using he

end SeedCore.V5.B8Delta
