import SeedCore.V5.Green.B8DeltaTranslateCalculus

/-!
Symmetric averaging along a line is a contraction on volume L².
Its square gives the triangular average. The identity on derivatives
is proved by integrating each scalar orbit and then using duality.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real InnerProductSpace

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f : R3 → ℝ}

theorem periodTranslate_segment (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 1 f)
    (v : R3) (a b : ℝ) :
    (∫ t in a..b, periodTranslate hL (t • v) (periodClass L (along_continuous hf v))) =
      periodTranslate hL (b • v) (periodClass L hf.continuous) -
        periodTranslate hL (a • v) (periodClass L hf.continuous) := by
  refine ext_inner_left ℝ fun g ↦ ?_
  let T := toDualMap ℝ (periodL2 L) g
  let u := periodClass L hf.continuous
  let d := periodClass L (along_continuous hf v)
  change T (∫ t in a..b, periodTranslate hL (t • v) d) =
    T (periodTranslate hL (b • v) u - periodTranslate hL (a • v) u)
  have hc := periodTranslate_line hL d v
  rw [← T.intervalIntegral_comp_comm (hc.intervalIntegrable a b), map_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_periodTranslate hL hp hf T v t)
    ((T.continuous.comp hc).intervalIntegrable _ _)

def axisAverage (hL : 0 < L) (v : R3) : periodL2 L →L[ℝ] periodL2 L :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ t : ℝ in -(1/2)..1/2, periodTranslate hL (t • v) u
      map_add' := by
        intro u w
        simp only [map_add]
        exact intervalIntegral.integral_add ((periodTranslate_line hL u v).intervalIntegrable _ _)
          ((periodTranslate_line hL w v).intervalIntegrable _ _)
      map_smul' := by
        intro c u
        simp only [map_smul, RingHom.id_apply, intervalIntegral.integral_smul] }
    1 (by
      intro u
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖u‖) (fun _ _ ↦ (LinearIsometry.norm_map _ u).le)).trans ?_
      norm_num)

theorem axisAverage_apply (hL : 0 < L) (v : R3) (u : periodL2 L) :
    axisAverage hL v u = ∫ t : ℝ in -(1/2)..1/2, periodTranslate hL (t • v) u := rfl

theorem axisAverage_bound (hL : 0 < L) (v : R3) (u : periodL2 L) :
    ‖axisAverage hL v u‖ ≤ ‖u‖ := by
  rw [axisAverage_apply]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ‖u‖) (fun _ _ ↦ (LinearIsometry.norm_map _ u).le)).trans ?_
  norm_num

theorem axisAverage_translate (hL : 0 < L) (v x : R3) (u : periodL2 L) :
    axisAverage hL v (periodTranslate hL x u) = periodTranslate hL x (axisAverage hL v u) := by
  rw [axisAverage_apply, axisAverage_apply, ← LinearIsometry.intervalIntegral_comp_comm]
  simp_rw [periodTranslate_comm hL _ x u]

theorem axisAverage_comm (hL : 0 < L) (v w : R3) (u : periodL2 L) :
    axisAverage hL v (axisAverage hL w u) = axisAverage hL w (axisAverage hL v u) := by
  rw [axisAverage_apply hL w, ← (axisAverage hL v).intervalIntegral_comp_comm
    ((periodTranslate_line hL u w).intervalIntegrable _ _), axisAverage_apply hL w]
  simp_rw [axisAverage_translate]

def axisTent (hL : 0 < L) (v : R3) := (axisAverage hL v).comp (axisAverage hL v)

theorem axisTent_apply (hL : 0 < L) (v : R3) (u : periodL2 L) :
    axisTent hL v u = axisAverage hL v (axisAverage hL v u) := rfl

theorem axisTent_translate (hL : 0 < L) (v x : R3) (u : periodL2 L) :
    axisTent hL v (periodTranslate hL x u) = periodTranslate hL x (axisTent hL v u) := by
  simp only [axisTent_apply, axisAverage_translate]

theorem axisTent_comm (hL : 0 < L) (v w : R3) (u : periodL2 L) :
    axisTent hL v (axisTent hL w u) = axisTent hL w (axisTent hL v u) := by
  simp only [axisTent_apply, axisAverage_comm hL v w]

theorem axisTent_bound (hL : 0 < L) (v : R3) (u : periodL2 L) :
    ‖axisTent hL v u‖ ≤ ‖u‖ := (axisAverage_bound hL v _).trans (axisAverage_bound hL v u)

end SeedCore.V5.B8Delta
