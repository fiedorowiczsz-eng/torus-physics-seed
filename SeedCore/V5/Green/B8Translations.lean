import SeedCore.V5.Green.B8SingleGrid
import Mathlib.Analysis.InnerProductSpace.Laplacian

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian

variable {f : X → ℝ}

theorem shift_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} (hg : Differentiable ℝ g) (x : X) :
    fderiv ℝ (fun y => g (x-y)) = fun y => -fderiv ℝ g (x-y) := by
  funext y
  have hh := (hg (x-y)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  exact hh.fderiv.trans (by ext v; simp)

theorem shift_lap (hf : ContDiff ℝ 2 f) (x y : X) :
    Δ (fun z => f (x-z)) y = Δ f (x-y) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply,
    shift_diff (hf.differentiable (by norm_num)) x]
  change ((fderiv ℝ (-(fun z => fderiv ℝ f (x-z))) y) _) _ = _
  rw [fderiv_neg,shift_diff hd x]
  simp

theorem lap_continuous (hf : ContDiff ℝ 2 f) : Continuous (fun x => -Δ f x) := by
  suffices hh : Continuous (Δ f) from hh.neg
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hd : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by simp)).continuous
  refine continuous_finsetSum Finset.univ ?_
  intro i _
  simp only [iteratedFDeriv_two_apply]
  exact (hd.clm_apply continuous_const).clm_apply continuous_const

theorem lap_compact (hs : HasCompactSupport f) : HasCompactSupport (fun x => -Δ f x) := by
  apply HasCompactSupport.of_support_subset_isCompact (hs.iteratedFDeriv (𝕜 := ℝ) 2).isCompact
  intro x hx
  refine subset_closure ?_
  intro h
  change iteratedFDeriv ℝ 2 f x = 0 at h
  apply hx
  simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,h]

theorem shift_compact (hs : HasCompactSupport f) (x : X) : HasCompactSupport (fun z => f (x-z)) :=
  hs.comp_homeomorph (Homeomorph.subLeft x)

end SeedCore.V5.B8PhysicalGreen
