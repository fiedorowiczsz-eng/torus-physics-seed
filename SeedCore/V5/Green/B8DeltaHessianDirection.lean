import SeedCore.V5.Green.B8DeltaHessianEnergy
import SeedCore.V5.Green.B8DeltaTranslateEstimate

/-!
Arbitrary directional Taylor remainders in volume L². The Euclidean
sum of all nine Hessian entries is used before integration, keeping
the same constant in every direction.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {u : R3 → ℝ}

theorem functional_square (T : R3 →L[ℝ] ℝ) (v : R3) :
    (T v) ^ 2 ≤ ‖v‖ ^ 2 * ∑ a, T (axes a) ^ 2 := by
  have he : T v = ∑ a, v a * T (axes a) := by
    have hr : ∑ a, v a • axes a = v := axes.sum_repr v
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg T hr).symm
  rw [he, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun a ↦ T (axes a))

theorem bilinear_square (T : R3 →L[ℝ] R3 →L[ℝ] ℝ) (v : R3) :
    (T v v) ^ 2 ≤ ‖v‖ ^ 4 * ∑ a, ∑ b, T (axes a) (axes b) ^ 2 := by
  have he := functional_square (T.flip v) v
  change (T v v) ^ 2 ≤ ‖v‖ ^ 2 * ∑ a, T (axes a) v ^ 2 at he
  refine he.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun a _ ↦ functional_square (T (axes a)) v)) (sq_nonneg _)).trans_eq ?_)
  rw [← Finset.mul_sum, ← mul_assoc, ← pow_add]

theorem along_bilinear (hu : ContDiff ℝ 2 u) (x v w : R3) :
    along v (along w u) x = fderiv ℝ (fderiv ℝ u) x v w := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiable_one x
  unfold along
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem hessian_direction_bound (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u)
    (v : R3) :
    ‖periodClass L (along_c2 (along_c3 hu v) v).continuous‖ ≤
      ‖v‖ ^ 2 * ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← pow_mul, periodClass_norm_sq, periodClass_norm_sq, hessian_energy hL hp hu]
  let F := fun (a b : Fin 3) (x : R3) ↦ along (axes a) (along (axes b) u) x ^ 2
  have hc (a b : Fin 3) : Continuous (F a b) :=
    (along_c2 (along_c3 hu (axes b)) (axes a)).continuous.pow 2
  have hi : Continuous (fun x ↦ ∑ a, ∑ b, F a b x) :=
    continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ hc a b
  have he : (∫ x in periodCell L, ∑ a, ∑ b, F a b x) =
      ∑ a, ∑ b, ∫ x in periodCell L, F a b x := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _
        (fun b _ ↦ periodCell_integrable hL (hc a b))
    · exact fun a _ ↦ periodCell_integrable hL (continuous_finsetSum _ fun b _ ↦ hc a b)
  rw [← he, ← integral_const_mul]
  refine integral_mono (periodCell_integrable hL
    ((along_c2 (along_c3 hu v) v).continuous.pow 2))
    ((periodCell_integrable hL hi).const_mul _) ?_
  intro x
  have hd : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  change along v (along v u) x ^ 2 ≤ ‖v‖ ^ 4 * ∑ a, ∑ b, F a b x
  simp only [F, along_bilinear hd]
  exact bilinear_square _ _

def tangentError (u : R3 → ℝ) (x v : R3) := u (x + v) - u x - along v u x

theorem tangentError_continuous (hu : ContDiff ℝ 2 u) :
    Continuous (Function.uncurry (tangentError u)) := by
  have hd := hu.continuous_fderiv (by norm_num)
  exact ((hu.continuous.comp (continuous_fst.add continuous_snd)).sub
    (hu.continuous.comp continuous_fst)).sub ((hd.comp continuous_fst).clm_apply continuous_snd)

theorem tangentError_direction (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u)
    (v : R3) :
    (∫ x in periodCell L, tangentError u x v ^ 2) ≤
      (‖v‖ ^ 2 * ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖) ^ 2 := by
  have hd : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have he := periodTranslate_remainder hL hp hd v 1
  rw [one_smul, one_smul, one_pow, mul_one, periodClass_translate hL hp, ← periodClass_sub,
    ← periodClass_sub] at he
  have ht := pow_le_pow_left₀ (norm_nonneg _) (he.trans (hessian_direction_bound hL hp hu v)) 2
  rw [periodClass_norm_sq] at ht
  exact ht

end SeedCore.V5.B8Delta
