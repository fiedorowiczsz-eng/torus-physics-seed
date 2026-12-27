import SeedCore.V5.Green.B8PhysicalLimit

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open Metric
open scoped ENNReal

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {R C : ℝ} {f : X → ℝ}

/-- The estimate is independent of the test within a common bounded
support and amplitude envelope. -/
theorem weak_bound (N : ℕ) (h : ℝ) (hR : 0 < R)
    (hf : AEStronglyMeasurable f volume) (hs : ∀ x, x ∉ ball 0 R → f x = 0)
    (hb : ∀ x ∈ ball (0 : X) R, ‖f x‖ ≤ C) :
    ‖(∫ x, cell N h x * f x) - ∫ x, coulomb x * f x‖ ≤
      C * ∫ x in ball (0 : X) R, ‖cell N h x - coulomb x‖ := by
  let μ := volume.restrict (ball (0 : X) R)
  have he (g : X → ℝ) : ∫ x, g x * f x = ∫ x in ball 0 R, g x * f x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hs x hx,mul_zero])).symm
  have ha : Integrable (cell N h) μ := memLp_one_iff_integrable.mp (cell_mem N h R 1)
  have hc : Integrable coulomb μ :=
    memLp_one_iff_integrable.mp ((coulomb_mem hR one_ne_zero ENNReal.one_ne_top).mpr (by norm_num))
  have hl : ∀ᵐ x ∂μ, ‖f x‖ ≤ C :=
    (ae_restrict_mem measurableSet_ball).mono hb
  rw [he,he,← integral_sub (ha.mul_bdd hf.restrict hl) (hc.mul_bdd hf.restrict hl),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ha.sub hc).norm.const_mul C) ?_
  filter_upwards [hl] with x hx
  rw [← sub_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem weak (H : Refinement N h) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun j => ∫ x, cell (N j) (h j) x * f x)
      atTop (𝓝 (∫ x, coulomb x * f x)) := by
  obtain ⟨r,hr⟩ := hs.isCompact.isBounded.subset_ball (0:X)
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have ht : tsupport f ⊆ ball 0 R := hr.trans (ball_subset_ball (le_max_left _ _))
  have hz (x : X) (hx : x ∉ ball 0 R) : f x = 0 := by
    by_contra hn
    exact hx (ht (subset_closure (show x ∈ Function.support f from hn)))
  obtain ⟨C,hb⟩ := (isCompact_closedBall (0:X) R).exists_bound_of_continuousOn hf.continuousOn
  have hi := (local_power H hR zero_lt_one (by norm_num)).const_mul C
  simp only [Real.rpow_one,mul_zero] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun j => weak_bound _ _ hR hf.aestronglyMeasurable hz
      (fun x hx => hb x (ball_subset_closedBall hx))) hi

end SeedCore.V5.B8PhysicalGreen
