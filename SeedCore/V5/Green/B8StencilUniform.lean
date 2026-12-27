import SeedCore.V5.Green.B8StencilPoint
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian Metric
variable {h : ℕ → ℝ} {f : X → ℝ}

theorem second_compact (hs : HasCompactSupport f) (i : Fin 3) : HasCompactSupport (second f i) := by
  apply HasCompactSupport.of_support_subset_isCompact (hs.iteratedFDeriv (𝕜 := ℝ) 2).isCompact
  intro x hx
  refine subset_closure ?_
  intro hz
  change iteratedFDeriv ℝ 2 f x = 0 at hz
  apply hx
  have he := congrArg (fun m => m ![unit i,unit i]) hz
  rw [iteratedFDeriv_two_apply] at he
  exact he

theorem term_uniform (hh : Tendsto h atTop (𝓝[>] 0)) (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) (i : Fin 3) :
    TendstoUniformly (fun j x => term (h j) f x i) (fun x => -second f i x) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have hu := (second_compact hs i).uniformContinuous_of_continuous (second_continuous hf i)
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    (hh.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hd)] with j hj hq
  intro x
  obtain ⟨y,hy,he⟩ := term_realized hf x i (mem_Ioi.mp hj)
  rw [he,dist_neg_neg,dist_comm]
  exact hδ (hy.trans hq)

theorem diff_uniform (hh : Tendsto h atTop (𝓝[>] 0)) (hf : ContDiff ℝ 2 f)
    (hs : HasCompactSupport f) :
    TendstoUniformly (fun j => diffOp (h j) f) (fun x => -Δ f x) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have hu (i : Fin 3) := Metric.tendstoUniformly_iff.mp (term_uniform hh hf hs i) (ε/4)
    (by positivity)
  filter_upwards [eventually_all.mpr hu] with j hj
  intro x
  rw [← second_sum,← Finset.sum_neg_distrib,diffOp,dist_eq_norm,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum
    (g := fun _ => ε/4) (fun i _ => ?_)).trans_lt ?_)
  · rw [← dist_eq_norm]; exact (hj i x).le
  · simp; linarith

theorem continuous_diff (a : ℝ) (hf : Continuous f) : Continuous (diffOp a f) := by
  unfold diffOp term
  fun_prop

theorem support_diff {R a : ℝ} (hs : ∀ x, R < ‖x‖ → f x = 0) (ha : |a| ≤ 1) (x : X)
    (hx : R+2 ≤ ‖x‖) : diffOp a f x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  let y := position a (axis i)
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = _ from axis_position a i,norm_smul,
      show ‖unit i‖ = 1 from (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i,mul_one]
    exact ha
  have hm : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  have hp : ‖x‖ ≤ ‖x+y‖ + ‖y‖ := by simpa using norm_sub_le (x+y) y
  change (2*f x - f (x+y) - f (x-y))/a^2 = 0
  rw [hs x (by linarith), hs (x+y) (by linarith), hs (x-y) (by linarith)]
  simp

end SeedCore.V5.B8PhysicalGreen
