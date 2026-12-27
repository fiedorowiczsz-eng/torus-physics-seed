import SeedCore.V5.Green.B8DeltaAxisIdentity
import SeedCore.V5.Green.B8DeltaTranslateEstimate

/-!
The tensor product of three one-dimensional tent averages shares the
exact second difference in each direction. Only the two transverse
averages enter the defect of the sampled potential.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {u : R3 → ℝ}

def axialFilter (hL : 0 < L) (h : ℝ) (a : Fin 3) := axisTent hL (h • axes a)

def transverseFilter (hL : 0 < L) (h : ℝ) (a : Fin 3) :=
  (axialFilter hL h (a + 1)).comp (axialFilter hL h (a + 2))

def tensorTent (hL : 0 < L) (h : ℝ) :=
  (axialFilter hL h 0).comp ((axialFilter hL h 1).comp (axialFilter hL h 2))

theorem tensorTent_split (hL : 0 < L) (h : ℝ) (a : Fin 3) (z : periodL2 L) :
    tensorTent hL h z = transverseFilter hL h a (axialFilter hL h a z) := by
  let A := axialFilter hL h
  have hc (i j : Fin 3) (w : periodL2 L) : A i (A j w) = A j (A i w) :=
    axisTent_comm hL _ _ _
  fin_cases a
  · change A 0 (A 1 (A 2 z)) = A 1 (A 2 (A 0 z))
    rw [hc 0 1, hc 0 2]
  · change A 0 (A 1 (A 2 z)) = A 2 (A 0 (A 1 z))
    rw [hc 1 2, hc 0 2]
  · rfl

theorem transverseFilter_translate (hL : 0 < L) (h : ℝ) (a : Fin 3)
    (x : R3) (z : periodL2 L) :
    transverseFilter hL h a (periodTranslate hL x z) =
      periodTranslate hL x (transverseFilter hL h a z) := by
  simp only [transverseFilter, ContinuousLinearMap.comp_apply, axialFilter, axisTent_translate]

theorem tensorTent_trace (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 2 u) (h : ℝ) :
    h ^ 2 • tensorTent hL h (-(periodClass L (laplacian_continuous hu))) =
      ∑ a, translateLap hL (h • axes a)
        (transverseFilter hL h a (periodClass L hu.continuous)) := by
  rw [← secondClass_trace L hu, ← Finset.sum_neg_distrib, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [tensorTent_split hL h a, ← map_smul, axialFilter, axisTent_identity hL hp hu h a]
  simp only [translateLap, map_add, map_sub, transverseFilter_translate]

theorem axisAverage_const (hL : 0 < L) (v : R3) (c : ℝ) :
    axisAverage hL v (periodClass L (continuous_const (y := c))) =
      periodClass L (continuous_const (y := c)) := by
  have he (x : R3) : periodTranslate hL x (periodClass L (continuous_const (y := c))) =
      periodClass L (continuous_const (y := c)) :=
    periodClass_translate hL (fun _ _ ↦ rfl) continuous_const x
  simp only [axisAverage_apply, he, intervalIntegral.integral_const]
  norm_num

theorem tensorTent_const (hL : 0 < L) (h c : ℝ) :
    tensorTent hL h (periodClass L (continuous_const (y := c))) =
      periodClass L (continuous_const (y := c)) := by
  simp only [tensorTent, axialFilter, ContinuousLinearMap.comp_apply, axisTent_apply, axisAverage_const]

theorem axialFilter_error (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u)
    (h : ℝ) (a : Fin 3) :
    ‖axialFilter hL h a (periodClass L hu.continuous) - periodClass L hu.continuous‖ ≤
      h ^ 2 * ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖ / 2 := by
  have hd : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  refine (axisTent_error hL hp hd (h • axes a)).trans ?_
  change ‖secondClass L hd (h • axes a)‖ / 2 ≤ _
  rw [secondClass_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hessian_entry_bound hL hp hu a a) (sq_nonneg _)) (by norm_num)

theorem transverseFilter_error (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u)
    (h : ℝ) (a : Fin 3) :
    ‖transverseFilter hL h a (periodClass L hu.continuous) - periodClass L hu.continuous‖ ≤
      h ^ 2 * ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖ := by
  let A := axialFilter hL h (a + 1)
  let B := axialFilter hL h (a + 2)
  let z := periodClass L hu.continuous
  refine (norm_sub_le_norm_sub_add_norm_sub (A (B z)) (A z) z).trans ?_
  rw [← map_sub]
  have hb : ‖A (B z - z)‖ ≤ ‖B z - z‖ := axisTent_bound hL _ _
  exact (add_le_add (hb.trans (axialFilter_error hL hp hu h (a+2)))
    (axialFilter_error hL hp hu h (a+1))).trans_eq (by ring)

end SeedCore.V5.B8Delta
