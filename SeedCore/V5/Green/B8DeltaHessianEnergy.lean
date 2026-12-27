import SeedCore.V5.Green.B8DeltaSmoothL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
For periodic functions, the integrated Hessian energy equals the
integrated square of the trace. The resulting L² bounds on the
directional derivatives have no dependence on the physical period.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian InnerProductSpace

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f u : R3 → ℝ}

theorem along_c3 (hf : ContDiff ℝ 4 f) (v : R3) :
    ContDiff ℝ 3 (along v f) :=
  (hf.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const

theorem along_c2 (hf : ContDiff ℝ 3 f) (v : R3) :
    ContDiff ℝ 2 (along v f) :=
  (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

theorem along_commute (hf : ContDiff ℝ 2 f) (v w : R3) :
    along v (along w f) = along w (along v f) := by
  funext x
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable_one x
  have he := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  unfold along
  rw [fderiv_clm_apply hd (differentiableAt_const w), fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using he.eq v w

theorem hessian_pair (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u)
    (v w : R3) :
    (∫ y in periodCell L, along v (along v u) y * along w (along w u) y) =
      ∫ y in periodCell L, along v (along w u) y ^ 2 := by
  have hv := along_c3 hu v
  have hw := along_c3 hu w
  have hi := periodic_parts hL ((hp.along_deriv w).along_deriv w) (hp.along_deriv v)
    ((along_c2 hw w).of_le (by norm_num)) (hv.of_le (by norm_num)) v
  have hj := periodic_parts hL (hp.along_deriv v) ((hp.along_deriv w).along_deriv v)
    (hv.of_le (by norm_num)) ((along_c2 hw v).of_le (by norm_num)) w
  rw [along_commute (hw.of_le (by norm_num)) v w] at hi
  rw [along_commute (hu.of_le (by norm_num)) w v] at hj
  simp_rw [mul_comm (along w (along w u) _), mul_comm (along w (along v (along w u)) _)] at hi
  rw [hi, hj, neg_neg]
  simp only [sq]

theorem hessian_energy (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u) :
    (∫ y in periodCell L, Δ u y ^ 2) =
      ∑ a, ∑ b, ∫ y in periodCell L, along (axes a) (along (axes b) u) y ^ 2 := by
  have he (y : R3) : Δ u y = ∑ a, along (axes a) (along (axes a) u) y :=
    laplacian_eq_sum_along axes (hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt
  have hc (a : Fin 3) := (along_c2 (along_c3 hu (axes a)) (axes a)).continuous
  simp only [he, sq (∑ _, _), Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun b _ ↦ hessian_pair hL hp hu _ _
    · exact fun b _ ↦ periodCell_integrable hL ((hc a).mul (hc b))
  · exact fun a _ ↦ periodCell_integrable hL (continuous_finsetSum _ fun b _ ↦ (hc a).mul (hc b))

theorem hessian_entry_bound (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u)
    (a b : Fin 3) :
    ‖periodClass L (along_c2 (along_c3 hu (axes b)) (axes a)).continuous‖ ≤
      ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [periodClass_norm_sq, periodClass_norm_sq, hessian_energy hL hp hu]
  let F := fun c d ↦ ∫ y in periodCell L, along (axes c) (along (axes d) u) y ^ 2
  have hn (c d : Fin 3) : 0 ≤ F c d := integral_nonneg fun _ ↦ sq_nonneg _
  exact (Finset.single_le_sum (f := F a) (fun d _ ↦ hn a d) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun c ↦ ∑ d, F c d)
      (fun c _ ↦ Finset.sum_nonneg fun d _ ↦ hn c d) (Finset.mem_univ a))

theorem poisson_trace_bound (hL : 0 < L) (hp : cubePeriodic L u)
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (he : -(Δ u) = periodNormalized L f) :
    ‖periodClass L (laplacian_continuous hu)‖ ≤ ‖periodClass L hf‖ := by
  have hc := laplacian_continuous hu
  let w := periodClass L hc.neg
  have hn : ‖w‖ = ‖periodClass L hc‖ := norm_neg (periodClass L hc)
  have hi : ‖w‖ ^ 2 = inner ℝ w (periodClass L hf) := by
    unfold w
    rw [periodClass_norm_sq, periodClass_inner]
    have hj (y) : (-(Δ u)) y ^ 2 = (-(Δ u)) y * f y - (-(Δ u)) y * periodMean L f := by
      conv_lhs => rw [sq]; rhs; rw [he, periodNormalized, Pi.sub_apply]
      ring
    simp_rw [hj]
    have hmul : IntegrableOn (fun y ↦ (-(Δ u)) y * f y) (periodCell L) volume :=
      periodCell_integrable hL (hc.neg.mul hf)
    rw [integral_sub hmul ((periodCell_integrable hL hc.neg).mul_const _), integral_mul_const]
    have hz : (∫ y in periodCell L, (-(Δ u)) y) = 0 := periodic_neg_laplacian_zero hL hp hu
    rw [hz, zero_mul, sub_zero]
  rw [← hn]
  by_cases hz : ‖w‖ = 0
  · rw [hz]
    exact norm_nonneg _
  have hw := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  apply (mul_le_mul_iff_right₀ hw).mp
  rw [← sq, hi]
  exact real_inner_le_norm _ _

end SeedCore.V5.B8Delta
