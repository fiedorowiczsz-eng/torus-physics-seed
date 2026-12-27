import SeedCore.V5.Green.B8StencilUniform

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian Metric
open scoped ENNReal
variable {N : ℕ → ℕ} {h : ℕ → ℝ} {f : X → ℝ}

theorem reflected (a : ℝ) (x : X) :
    diffOp a (fun y => f (0-y)) (0-x) = diffOp a f x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [term,term,zero_sub,zero_sub,zero_sub,zero_sub,neg_neg,neg_add,neg_sub,neg_neg,
    ← sub_eq_add_neg,sub_neg_eq_add,add_comm (position a (axis i))]
  ring

theorem weak_stencil (H : Refinement N h) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    Tendsto (fun j => ∫ x, cell (N j) (h j) x * diffOp (h j) f x)
      atTop (𝓝 (∫ x, coulomb x * (-Δ f x))) := by
  obtain ⟨r,hr⟩ := hs.isCompact.isBounded.subset_ball (0:X)
  let R := max r 1 + 2
  have hR : 0 < R := by unfold R; linarith [le_max_right r (1:ℝ)]
  have hs₁ (x : X) (hx : max r 1 < ‖x‖) : f x = 0 := by
    by_contra hn
    have hu := mem_ball_zero_iff.mp (hr (subset_closure (show x ∈ Function.support f from hn)))
    exact (hu.trans_le (le_max_left _ _)).not_ge hx.le
  let S := ball (0 : X) R
  have hS : MeasurableSet S := measurableSet_ball
  have hd := diff_uniform H.mesh hf hs
  have he : ∀ᶠ j in atTop, ∀ x, x ∉ S → diffOp (h j) f x = 0 := by
    filter_upwards [H.mesh.eventually self_mem_nhdsWithin,
      (H.mesh.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with j hj hu
    intro x hx
    apply support_diff hs₁ _ x (le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h)))
    rw [abs_of_pos (show 0 < h j from hj)]
    exact hu.le
  have hw (x : X) (hx : x ∉ S) : -Δ f x = 0 :=
    tendsto_nhds_unique (hd.tendsto_at x) (tendsto_const_nhds.congr' (he.mono fun j hj =>
      (hj x hx).symm))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (fun x hx => by rw [hw x hx,mul_zero])]
  obtain ⟨C,hb⟩ := (isCompact_closedBall (0:X) R).exists_bound_of_continuousOn
    (lap_continuous hf).continuousOn
  have hc : IntegrableOn coulomb S :=
    memLp_one_iff_integrable.mp ((coulomb_mem hR one_ne_zero ENNReal.one_ne_top).mpr (by norm_num))
  have hi : IntegrableOn (fun x : X => ‖x‖⁻¹) S := by
    simpa only [Real.rpow_neg_one] using (power_iff hR 1).mpr (by norm_num)
  have hz : ∀ᵐ x : X ∂volume, x ≠ 0 := by simp [ae_iff]
  suffices hcvg : Tendsto (fun j => ∫ x in S, cell (N j) (h j) x * diffOp (h j) f x)
      atTop (𝓝 (∫ x in S, coulomb x * (-Δ f x))) by
    apply hcvg.congr'
    filter_upwards [he] with j hj
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hj x hx,mul_zero])
  have hi' := ((hi.const_mul majorant).add hc.norm).mul_const (1+C)
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun j => ?_) ?_ hi' ?_
  · exact ((cell_measurable _ _).mul (continuous_diff _ hf.continuous).measurable).aestronglyMeasurable
  · filter_upwards [dominated H R,Metric.tendstoUniformly_iff.mp hd 1 one_pos] with j hj hu
    filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hz] with x hx hn
    have hv := hu x
    rw [dist_comm,dist_eq_norm] at hv
    rw [norm_mul]
    exact mul_le_mul ((norm_le_norm_sub_add _ (coulomb x)).trans
      (add_le_add_left (hj x (mem_ball_zero_iff.mp hx).le hn) _))
      ((norm_le_norm_sub_add _ (-Δ f x)).trans
        (add_le_add hv.le (hb x (ball_subset_closedBall hx)))) (norm_nonneg _) (by
          change 0 ≤ majorant * ‖x‖⁻¹ + ‖coulomb x‖
          have hm := majorant_pos
          positivity)
  · filter_upwards [ae_restrict_of_ae hz] with x hx
    exact (pointwise H hx).mul (hd.tendsto_at x)

end SeedCore.V5.B8PhysicalGreen
