import SeedCore.V5.Green.B8DeltaTileAverage
import SeedCore.V5.Green.B8DeltaTensorTent

/-!
Physical translations by one step induce exactly the two SEED
permutations on volume averages. The identity on smooth data includes
the seam, and then extends to the Hilbert space by continuity.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ}

theorem tileAverage_after (hL : 0 < L) (i : Cube k) (a : Fin 3) (z : periodL2 L) :
    tileAverage L k (periodTranslate hL (periodMesh L k • axes a) z) i =
      tileAverage L k z (after (n := side k) a i) := by
  let v := periodMesh L k • axes a
  refine periodSmooth_induction hL (P := fun u ↦ tileAverage L k (periodTranslate hL v u) i =
    tileAverage L k u (after (n := side k) a i)) ?_ ?_ z
  · exact isClosed_eq ((continuous_apply i).comp
      ((tileAverage L k).continuous.comp (periodTranslate hL v).continuous))
      ((continuous_apply _).comp (tileAverage L k).continuous)
  · intro f hp hf
    rw [periodClass_translate hL hp hf.continuous, tileAverage_class hL, tileAverage_class hL,
      integral_periodTile_shift, integral_periodTile_shift L (after (n := side k) a i)]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    change f (grid (periodMesh L k) i + y + v) =
      f (grid (periodMesh L k) (after (n := side k) a i) + y)
    rw [add_right_comm, periodic_after hp (periodMesh_width L k)]

theorem tileAverage_before (hL : 0 < L) (i : Cube k) (a : Fin 3) (z : periodL2 L) :
    tileAverage L k (periodTranslate hL (-(periodMesh L k • axes a)) z) i =
      tileAverage L k z (before (n := side k) a i) := by
  have he := tileAverage_after hL (before (n := side k) a i) a
    (periodTranslate hL (-(periodMesh L k • axes a)) z)
  rw [periodTranslate_add, add_neg_cancel, periodTranslate_zero, after_before_node] at he
  exact he.symm

theorem tileAverage_translateLap (hL : 0 < L) (k : ℕ) (a : Fin 3) (z : periodL2 L) :
    tileAverage L k (translateLap hL (periodMesh L k • axes a) z) =
      axisLap (k := k) a (tileAverage L k z) := by
  funext i
  rw [translateLap, map_add, map_sub, map_sub, Pi.add_apply, Pi.sub_apply, Pi.sub_apply,
    tileAverage_after, tileAverage_before, axisLap_eq]
  ring

theorem tileAverage_tensor_trace (hL : 0 < L) (k : ℕ) {u : R3 → ℝ}
    (hp : cubePeriodic L u) (hu : ContDiff ℝ 2 u) :
    periodMesh L k ^ 2 • tileAverage L k
      (tensorTent hL (periodMesh L k) (-(periodClass L (laplacian_continuous hu)))) =
      ∑ a, axisLap (k := k) a (tileAverage L k
        (transverseFilter hL (periodMesh L k) a (periodClass L hu.continuous))) := by
  rw [← map_smul, tensorTent_trace hL hp hu, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ tileAverage_translateLap hL k a _

end SeedCore.V5.B8Delta
