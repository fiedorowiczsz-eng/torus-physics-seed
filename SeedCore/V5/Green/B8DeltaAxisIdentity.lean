import SeedCore.V5.Green.B8DeltaAxisAverage
import SeedCore.V5.Green.B8DeltaHessianEnergy

/-!
Applying the centered one-dimensional tent filter to the second
derivative gives the centered second difference exactly. In particular
there is no consistency residual at high frequency in this identity.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f : R3 → ℝ}

theorem axisAverage_derivative (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 1 f) (v : R3) :
    axisAverage hL v (periodClass L (along_continuous hf v)) =
      periodTranslate hL ((1/2 : ℝ) • v) (periodClass L hf.continuous) -
        periodTranslate hL ((-(1/2) : ℝ) • v) (periodClass L hf.continuous) :=
  periodTranslate_segment hL hp hf v _ _

theorem axisTent_derivative (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f) (v : R3) :
    axisTent hL v (periodClass L (along_continuous (along_contDiff hf v) v)) =
      periodTranslate hL v (periodClass L hf.continuous) - periodClass L hf.continuous -
        (periodClass L hf.continuous - periodTranslate hL (-v) (periodClass L hf.continuous)) := by
  rw [axisTent_apply, axisAverage_derivative hL (hp.along_deriv v) (along_contDiff hf v),
    map_sub, axisAverage_translate, axisAverage_translate,
    axisAverage_derivative hL hp (hf.of_le (by norm_num))]
  simp only [map_sub, periodTranslate_add, ← add_smul, add_neg_cancel, neg_add_cancel,
    show (1/2 : ℝ) + 1/2 = 1 by norm_num,
    show (-(1/2) : ℝ) + -(1/2) = -1 by norm_num, one_smul, zero_smul, neg_one_smul,
    periodTranslate_zero]

theorem along_smul_vector (c : ℝ) (v : R3) (f : R3 → ℝ) :
    along (c • v) f = c • along v f := by
  funext x
  rw [along, map_smul]
  rfl

theorem along_twice_smul (hf : ContDiff ℝ 2 f) (c : ℝ) (v : R3) :
    along (c • v) (along (c • v) f) = c ^ 2 • along v (along v f) := by
  rw [along_smul_vector, along_smul_vector c v f, sq, mul_smul]
  congr 1
  funext x
  rw [along, fderiv_const_smul ((along_contDiff hf v).differentiable_one x)]
  rfl

def secondClass (L : ℝ) (hf : ContDiff ℝ 2 f) (v : R3) :=
  periodClass L (along_continuous (along_contDiff hf v) v)

theorem secondClass_smul (L : ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) (v : R3) :
    secondClass L hf (c • v) = c ^ 2 • secondClass L hf v := by
  unfold secondClass
  rw [← periodClass_smul]
  apply Lp.ext
  refine (periodClass_ae _ _).trans (Filter.EventuallyEq.trans ?_ (periodClass_ae _ _).symm)
  exact Filter.Eventually.of_forall (congrFun (along_twice_smul hf c v))

def translateLap (hL : 0 < L) (v : R3) (u : periodL2 L) :=
  (u - periodTranslate hL v u) + (u - periodTranslate hL (-v) u)

theorem axisTent_identity (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f)
    (h : ℝ) (a : Fin 3) :
    h ^ 2 • axisTent hL (h • axes a) (-(secondClass L hf (axes a))) =
      translateLap hL (h • axes a) (periodClass L hf.continuous) := by
  rw [← map_smul, smul_neg, ← secondClass_smul, map_neg, secondClass,
    axisTent_derivative hL hp hf, translateLap]
  abel

theorem secondClass_trace (L : ℝ) (hf : ContDiff ℝ 2 f) :
    (∑ a, secondClass L hf (axes a)) = periodClass L (laplacian_continuous hf) := by
  rw [Fin.sum_univ_three]
  unfold secondClass
  rw [← periodClass_add, ← periodClass_add]
  apply Lp.ext
  refine (periodClass_ae _ _).trans (Filter.EventuallyEq.trans ?_ (periodClass_ae _ _).symm)
  filter_upwards with x
  simp only [Pi.add_apply, laplacian_eq_sum_along axes hf.contDiffAt, Fin.sum_univ_three]

end SeedCore.V5.B8Delta
