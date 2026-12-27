import SeedCore.V5.Green.B8DeltaTorusMesh
import SeedCore.V5.Green.B8DeltaProduct
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Periodic integration by parts from translation invariance of the actual
volume integral. The functions need only the derivatives used below.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f g : R3 → ℝ}

theorem cubePeriodic.along_deriv (hp : cubePeriodic L f) (v : R3) :
    cubePeriodic L (along v f) := by
  intro a x
  rw [along, ← fderiv_comp_add_right, (hp a).funext]
  rfl

theorem cubePeriodic.uniform_bound (hL : 0 < L) (hp : cubePeriodic L f) (hf : Continuous f) :
    ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hb⟩ := (isCompact_closedBall (0 : R3) (2 * L)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨B, fun x ↦ ?_⟩
  obtain ⟨y, hy, hv⟩ := hp.representative hL x
  rw [← hv]
  exact hb y hy

theorem periodic_along_zero (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 1 f)
    (v : R3) :
    (∫ y in periodCell L, along v f y) = 0 := by
  let F := fun (t : ℝ) (y : R3) ↦ f (y + t • v)
  let F' := fun (t : ℝ) (y : R3) ↦ along v f (y + t • v)
  have hc : Continuous (along v f) := along_continuous hf v
  obtain ⟨B, hb⟩ := (hp.along_deriv v).uniform_bound hL hc
  have hd (t : ℝ) (y : R3) : HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    have hu : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
    exact (hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt t hu
  have hF (t : ℝ) : Continuous (F t) := hf.continuous.comp (continuous_id.add continuous_const)
  have hF' (t : ℝ) : Continuous (F' t) := hc.comp (continuous_id.add continuous_const)
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (periodCell L)) (x₀ := (0 : ℝ)) (F := F) (F' := F')
    (bound := fun _ ↦ B) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t ↦ (hF t).aestronglyMeasurable)
    (periodCell_integrable hL (hF 0)) (hF' 0).aestronglyMeasurable
    (Eventually.of_forall fun y t _ ↦ hb (y + t • v))
    (periodCell_integrable hL continuous_const)
    (Eventually.of_forall fun y t _ ↦ hd t y)).2
  have he : (fun t ↦ ∫ y in periodCell L, F t y) = fun _ ↦ ∫ y in periodCell L, f y := by
    funext t
    exact (div_left_inj₀ (show L ^ 3 ≠ 0 by positivity)).mp
      (periodMean_translate hL hp hf.continuous (t • v))
  rw [he] at ht
  simpa only [F', zero_smul, add_zero] using ht.unique (hasDerivAt_const _ _)

theorem periodic_parts (hL : 0 < L) (hp : cubePeriodic L f) (hq : cubePeriodic L g)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (v : R3) :
    (∫ y in periodCell L, f y * along v g y) = -∫ y in periodCell L, along v f y * g y := by
  have hm : cubePeriodic L (f * g) := fun a y ↦ by
    simp only [Pi.mul_apply, hp a y, hq a y]
  have he := periodic_along_zero hL hm (hf.mul hg) v
  rw [along_product hf hg] at he
  simp only [Pi.mul_apply, Pi.add_apply] at he
  have hi : IntegrableOn (fun y ↦ f y * along v g y) (periodCell L) volume :=
    periodCell_integrable hL (hf.continuous.mul (along_continuous hg v))
  have hj : IntegrableOn (fun y ↦ g y * along v f y) (periodCell L) volume :=
    periodCell_integrable hL (hg.continuous.mul (along_continuous hf v))
  rw [integral_add hi hj] at he
  simp_rw [mul_comm (along v f _)]
  exact eq_neg_of_add_eq_zero_left he

theorem periodic_parts_twice (hL : 0 < L) (hp : cubePeriodic L f) (hq : cubePeriodic L g)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (v : R3) :
    (∫ y in periodCell L, f y * along v (along v g) y) =
      ∫ y in periodCell L, along v (along v f) y * g y := by
  rw [periodic_parts hL hp (hq.along_deriv v) (hf.of_le (by norm_num)) (along_contDiff hg v),
    periodic_parts hL (hp.along_deriv v) hq (along_contDiff hf v) (hg.of_le (by norm_num)),
    neg_neg]

theorem periodic_green_identity (hL : 0 < L) (hp : cubePeriodic L f) (hq : cubePeriodic L g)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ y in periodCell L, f y * (-(Δ g y))) = ∫ y in periodCell L, (-(Δ f y)) * g y := by
  have h₁ : ∀ y, Δ f y = ∑ i, along (axes i) (along (axes i) f) y :=
    fun _ ↦ laplacian_eq_sum_along axes hf.contDiffAt
  have h₂ : ∀ y, Δ g y = ∑ i, along (axes i) (along (axes i) g) y :=
    fun _ ↦ laplacian_eq_sum_along axes hg.contDiffAt
  simp only [h₁, h₂, mul_neg, neg_mul, integral_neg, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ periodic_parts_twice hL hp hq hf hg (axes i))
  · exact fun i _ ↦ periodCell_integrable hL
      ((along_continuous (along_contDiff hf _) _).mul hg.continuous)
  · exact fun i _ ↦ periodCell_integrable hL
      (hf.continuous.mul (along_continuous (along_contDiff hg _) _))

theorem periodic_neg_laplacian_zero (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f) :
    (∫ y in periodCell L, -(Δ f y)) = 0 := by
  have he := periodic_green_identity (f := fun _ ↦ 1) hL (fun _ _ ↦ rfl) hp contDiff_const hf
  simpa using he

end SeedCore.V5.B8Delta
