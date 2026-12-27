import SeedCore.V5.Green.B8DeltaGridInverse
import SeedCore.V5.Green.B8DeltaTileShift

/-!
A single finite solve on the original grid. The input consists of
volume moments: one symmetric tent filter along each axis, followed by
averaging over each sampling box. In each coordinate the resulting
weight is a quadratic B-spline. No values of an L² class at a point
enter the scheme.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian
open SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f u : R3 → ℝ}

def momentSource (hL : 0 < L) (k : ℕ) :=
  (tileAverage L k).comp (tensorTent hL (periodMesh L k))

def momentSolve (hL : 0 < L) (k : ℕ) :=
  (gridInverse k (periodMesh L k)).comp (momentSource hL k)

def volumeInverse (hL : 0 < L) := (periodRestrict L).comp (torusInverseL2 hL)

theorem volumeInverse_class (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 4 f) :
    volumeInverse hL (periodClass L hf.continuous) =
      periodClass L (torusPotential_contDiff hL (n := 4) (by decide) hf).continuous := by
  rw [volumeInverse, ContinuousLinearMap.comp_apply, periodRestrict_eq]
  apply Lp.ext
  refine MemLp.coeFn_toLp _ |>.trans (Filter.EventuallyEq.trans ?_ (periodClass_ae _ _).symm)
  exact Filter.Eventually.of_forall (congrFun
    (torusInverseL2_eq hL hp hf.continuous (memLp_period_continuous L hf.continuous)))

theorem momentSolve_seed (hL : 0 < L) (k : ℕ) (z : periodL2 L) (i : Cube k) :
    momentSolve hL k z i = periodMesh L k ^ 2 *
      lapGreen (n := side k) (gridNormalized (momentSource hL k z)) i :=
  gridInverse_seed _ _ _ _

theorem momentSolve_zero_mean (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    (∑ i, momentSolve hL k z i) = 0 := gridInverse_zero_mean _ _ _

theorem momentSource_constant (hL : 0 < L) (k : ℕ) (c : ℝ) :
    momentSource hL k (periodClass L (continuous_const (y := c))) = fun _ ↦ c := by
  rw [momentSource, ContinuousLinearMap.comp_apply, tensorTent_const]
  exact funext (tileAverage_const hL c)

theorem momentSolve_constant (hL : 0 < L) (k : ℕ) (c : ℝ) :
    momentSolve hL k (periodClass L (continuous_const (y := c))) = 0 := by
  funext i
  rw [momentSolve, ContinuousLinearMap.comp_apply, momentSource_constant, gridInverse_sum,
    ← Finset.sum_mul, chargeGreen_zero_mean, zero_mul, mul_zero]
  rfl

theorem momentSource_factor (hL : 0 < L) (k : ℕ) (hf : Continuous f)
    (hp : cubePeriodic L u) (hu : ContDiff ℝ 2 u) (he : -(Δ u) = periodNormalized L f)
    (i : Cube k) :
    periodMesh L k ^ 2 * (momentSource hL k (periodClass L hf) i - periodMean L f) =
      ∑ a, axisLap (k := k) a (tileAverage L k
        (transverseFilter hL (periodMesh L k) a (periodClass L hu.continuous))) i := by
  have hc : -(periodClass L (laplacian_continuous hu)) =
      periodClass L hf - periodClass L (continuous_const (y := periodMean L f)) := by
    change periodClass L (laplacian_continuous hu).neg = _
    rw [← periodClass_sub]
    apply Lp.ext
    refine (periodClass_ae _ _).trans (Filter.EventuallyEq.trans ?_ (periodClass_ae _ _).symm)
    exact Filter.Eventually.of_forall (congrFun he)
  have ht := tileAverage_tensor_trace hL k hp hu
  rw [hc, map_sub, tensorTent_const, map_sub] at ht
  have hi := congrFun ht i
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, tileAverage_const hL, Finset.sum_apply] at hi
  exact hi

theorem momentSolve_smooth_rate (hL : 0 < L) (k : ℕ)
    (hq : cubePeriodic L f) (hf : ContDiff ℝ 4 f) :
    meshL2 (periodMesh L k) (momentSolve hL k (periodClass L hf.continuous) -
      tileAverage L k (volumeInverse hL (periodClass L hf.continuous))) ≤
        3 * (periodMesh L k ^ 2 * ‖periodClass L hf.continuous‖) := by
  let h := periodMesh L k
  let u := torusPotential L f
  have hp := torusPotential_periodic hL hq hf.continuous
  have hu : ContDiff ℝ 4 u := torusPotential_contDiff hL (n := 4) (by decide) hf
  have he : -(Δ u) = periodNormalized L f :=
    torusPotential_poisson hL hq (hf.of_le (by norm_num))
  let z := periodClass L hu.continuous
  let v := momentSource hL k (periodClass L hf.continuous)
  let w := fun a ↦ tileAverage L k (transverseFilter hL h a z)
  have hfac := momentSource_factor hL k hf.continuous hp (hu.of_le (by norm_num)) he
  rw [volumeInverse_class hL hq hf]
  refine meshL2_defect_bound (e := fun a ↦ w a - tileAverage L k z) (periodMesh_pos hL k)
    ?_ (gridInverse_defect h (periodMean L f) v (tileAverage L k z) w hfac) ?_
  · have hm := torusPotential_zero_mean hL hq (hf.of_le (by norm_num))
    rw [periodMean, div_eq_zero_iff] at hm
    have hz := hm.resolve_right (by positivity)
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, momentSolve_zero_mean, periodClass,
      tileAverage_sum hL, hz, zero_div, sub_zero]
  · intro a
    unfold w
    rw [← map_sub]
    refine (tileAverage_bound hL k _).trans ((transverseFilter_error hL hp hu h a).trans ?_)
    exact mul_le_mul_of_nonneg_left (poisson_trace_bound hL hp (hu.of_le (by norm_num))
      hf.continuous he) (sq_nonneg _)

theorem momentSolve_rate (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    meshL2 (periodMesh L k) (momentSolve hL k z - tileAverage L k (volumeInverse hL z)) ≤
      3 * (periodMesh L k ^ 2 * ‖z‖) := by
  refine periodSmooth_induction hL (P := fun w ↦ meshL2 (periodMesh L k)
    (momentSolve hL k w - tileAverage L k (volumeInverse hL w)) ≤
      3 * (periodMesh L k ^ 2 * ‖w‖)) ?_ (fun _ hp hf ↦ momentSolve_smooth_rate hL k hp hf) z
  apply isClosed_le
  · unfold meshL2
    simp only [Pi.sub_apply]
    fun_prop
  · fun_prop

end SeedCore.V5.B8Delta
