import SeedCore.V5.Green.B8DeltaHessianDirection
import SeedCore.V5.Green.B8DeltaAffineTile
import Mathlib.MeasureTheory.Integral.Prod

/-!
Taylor errors over a cell and its forward shifts are controlled by a
common box of displacements. Integrating in the base point first makes
the Hessian estimate available without any pointwise derivative bound.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian Set Metric

namespace SeedCore.V5.B8Delta

variable {L h : ℝ} {u : R3 → ℝ} {x : R3} {k : ℕ}

def tangentBox (h : ℝ) (u : R3 → ℝ) (x : R3) :=
  ∫ v in periodCell (4 * h), tangentError u x v ^ 2

theorem tangentError_product (hu : ContDiff ℝ 2 u) (L h : ℝ) :
    Integrable (Function.uncurry (fun x v ↦ tangentError u x v ^ 2))
      ((volume.restrict (periodCell L)).prod (volume.restrict (periodCell (4 * h)))) := by
  rw [Measure.prod_restrict]
  have hc : Continuous (Function.uncurry (fun x v ↦ tangentError u x v ^ 2)) :=
    (tangentError_continuous hu).pow 2
  have hk := (isCompact_closedBall (0 : R3) L).prod (isCompact_closedBall (0 : R3) (4 * h))
  exact (hc.continuousOn.integrableOn_compact hk).mono_set
    (Set.prod_mono (periodCell_subset_closedBall _) (periodCell_subset_closedBall _))

theorem tangentBox_integrable (hu : ContDiff ℝ 2 u) (L h : ℝ) :
    IntegrableOn (tangentBox h u) (periodCell L) volume :=
  (tangentError_product hu L h).integral_prod_left

theorem tangentBox_bound (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u)
    (hh : 0 < h) :
    (∫ x in periodCell L, tangentBox h u x) ≤
      (4 * h) ^ 3 * (12 * h ^ 2 *
        ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖) ^ 2 := by
  have hi := tangentError_product (hu.of_le (by norm_num)) L h
  let M := ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖
  have hm : 0 ≤ M := norm_nonneg _
  unfold tangentBox
  rw [integral_integral_swap hi]
  have hb : IntegrableOn (fun _ : R3 ↦ (12 * h ^ 2 * M) ^ 2) (periodCell (4 * h)) volume :=
    periodCell_integrable (by positivity) continuous_const
  refine (integral_mono_ae hi.integral_prod_right hb ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (measurableSet_periodCell (4 * h))] with v hv
    have hv' : ‖v‖ ^ 2 ≤ 12 * h ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        _ ≤ ∑ _a : Fin 3, (2 * h) ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have he := mem_periodCell.mp hv a
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
        _ = _ := by simp [nsmul_eq_mul]; ring
    exact (tangentError_direction hL hp hu v).trans (pow_le_pow_left₀
      (mul_nonneg (sq_nonneg _) hm) (mul_le_mul_of_nonneg_right hv' hm) 2)
  · rw [setIntegral_const, measureReal_def, volume_periodCell, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem periodTile_step_inside {i : Cube k} (hx : x ∈ periodTile L i)
    {y v : R3} (hy : y ∈ periodTile L i) (hv : ∀ a, |v a| ≤ periodMesh L k) :
    y + v - x ∈ periodCell (4 * periodMesh L k) := by
  refine mem_periodCell.mpr fun a ↦ ?_
  have h₁ := mem_cell.mp hx a
  have h₂ := mem_cell.mp hy a
  rw [PiLp.sub_apply] at h₁ h₂
  rw [PiLp.sub_apply, PiLp.add_apply]
  have h₃ := abs_le.mp (hv a)
  constructor <;> linarith

theorem tangentBox_tile (hL : 0 < L) (hu : ContDiff ℝ 2 u) {i : Cube k}
    (hx : x ∈ periodTile L i) {v : R3} (hv : ∀ a, |v a| ≤ periodMesh L k) :
    (∫ y in periodTile L i, tangentError u x (y + v - x) ^ 2) ≤
      tangentBox (periodMesh L k) u x := by
  let s := (fun z : R3 ↦ z - (v - x)) ⁻¹' periodTile L i
  have hs : MeasurableSet s := (measurableSet_periodTile _ _).preimage (measurable_id.sub_const _)
  have he : s ⊆ periodCell (4 * periodMesh L k) := by
    intro z hz
    have ht := periodTile_step_inside hx (y := z - (v - x)) hz hv
    rwa [show z - (v - x) + v - x = z by abel] at ht
  have hc : Continuous (fun z ↦ tangentError u x z ^ 2) :=
    ((tangentError_continuous hu).comp (continuous_const.prodMk continuous_id)).pow 2
  have hh := periodMesh_pos hL k
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set
    (periodCell_integrable (by positivity) hc) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      he.eventuallySubset)
  rw [← integral_indicator (measurableSet_periodTile L i), ← integral_indicator hs,
    ← integral_add_right_eq_self (s.indicator (fun z ↦ tangentError u x z ^ 2)) (v - x)]
  apply integral_congr_ae
  filter_upwards with y
  have hm : y + (v - x) ∈ s ↔ y ∈ periodTile L i := by simp [s]
  by_cases hy : y ∈ periodTile L i
  · rw [indicator_of_mem hy, indicator_of_mem (hm.mpr hy), add_sub_assoc]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt hm.mp hy)]

end SeedCore.V5.B8Delta
