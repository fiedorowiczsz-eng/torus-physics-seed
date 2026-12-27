import SeedCore.V5.Green.B8DeltaAffineDefect
import SeedCore.V5.Green.B8DeltaMomentSolve

/-!
One original finite SEED inverse gives second-order convergence in
operator norm from L² to L². The input is a vector of local volume
moments. The affine extension preserves all cell means and hence the
zero mode. The comparison uses the true inverse on the full volume cell.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ}

def momentInverse (hL : 0 < L) (k : ℕ) :=
  (affineReconstruction hL k).comp (momentSolve hL k)

theorem momentInverse_means (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    tileAverage L k (momentInverse hL k z) = momentSolve hL k z :=
  tileAverage_reconstruction hL _

theorem momentInverse_zero_mean (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    (∫ x in periodCell L, momentInverse hL k z x) = 0 := by
  rw [momentInverse, ContinuousLinearMap.comp_apply, affineReconstruction_mass,
    momentSolve_zero_mean, mul_zero]

theorem momentInverse_constant (hL : 0 < L) (k : ℕ) (c : ℝ) :
    momentInverse hL k (periodClass L (continuous_const (y := c))) = 0 := by
  rw [momentInverse, ContinuousLinearMap.comp_apply, momentSolve_constant, map_zero]

theorem inverse_cell_reconstruction (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    ‖affineReconstruction hL k (tileAverage L k (volumeInverse hL z)) - volumeInverse hL z‖ ≤
      672 * (periodMesh L k ^ 2 * ‖z‖) := by
  refine periodSmooth_induction hL (P := fun w ↦
    ‖affineReconstruction hL k (tileAverage L k (volumeInverse hL w)) - volumeInverse hL w‖ ≤
      672 * (periodMesh L k ^ 2 * ‖w‖)) ?_ ?_ z
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro f hp hf
    have hu := torusPotential_contDiff hL (n := 4) (by decide) hf
    have hq := torusPotential_periodic hL hp hf.continuous
    have he := torusPotential_poisson hL hp (hf.of_le (by norm_num))
    rw [volumeInverse_class hL hp hf]
    refine (affineProfile_defect_L2 hL hq hu k).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (poisson_trace_bound hL hq (hu.of_le (by norm_num)) hf.continuous he)
        (sq_nonneg _)) (by norm_num)

theorem momentInverse_error (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    ‖momentInverse hL k z - volumeInverse hL z‖ ≤ 693 * periodMesh L k ^ 2 * ‖z‖ := by
  let y := tileAverage L k (volumeInverse hL z)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (affineReconstruction hL k y) _).trans ?_
  rw [momentInverse, ContinuousLinearMap.comp_apply, ← map_sub]
  have hs := (affineReconstruction_bound hL (momentSolve hL k z - y)).trans
    (mul_le_mul_of_nonneg_left (momentSolve_rate hL k z) (by norm_num))
  exact (add_le_add hs (inverse_cell_reconstruction hL k z)).trans_eq (by ring)

theorem momentInverse_rate (hL : 0 < L) (k : ℕ) :
    ‖momentInverse hL k - volumeInverse hL‖ ≤ 693 * periodMesh L k ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (momentInverse_error hL k)

theorem momentInverse_tendsto (hL : 0 < L) :
    Tendsto (momentInverse hL) atTop (𝓝 (volumeInverse hL)) := by
  have ht := ((periodMesh_tendsto L).pow 2).const_mul 693
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  have hs := squeeze_zero (fun k ↦ (momentInverse hL k - volumeInverse hL).opNorm_nonneg)
    (momentInverse_rate hL) ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hs

end SeedCore.V5.B8Delta
