import SeedCore.V5.Green.B8DeltaBase
import SeedCore.V5.Green.B8DeltaParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Classical derivatives of the Green kernel. A single computation covers
both the smooth regularization and harmonicity of the singular kernel
away from the pole.
-/

set_option autoImplicit false

noncomputable section

open InnerProductSpace Laplacian Real Filter
open scoped RealInnerProductSpace Topology

namespace SeedCore.V5.B8Delta

variable {x : R3} {ε : ℝ}

theorem greenReg_contDiffAt (h : 0 < ‖x‖ ^ 2 + ε ^ 2) :
    ContDiffAt ℝ 2 (greenReg ε) x := by
  have ht : ContDiffAt ℝ 2 (fun y : R3 ↦ ‖y‖ ^ 2 + ε ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt.add contDiffAt_const
  have hs := ht.sqrt h.ne'
  exact ContDiffAt.fun_div (f := fun _ : R3 ↦ (1 : ℝ))
    (g := fun y : R3 ↦ 4 * π * √(‖y‖ ^ 2 + ε ^ 2)) contDiffAt_const
    (contDiffAt_const.mul hs) (by positivity)

theorem greenReg_contDiff (hε : 0 < ε) : ContDiff ℝ 2 (greenReg ε) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ greenReg_contDiffAt (by positivity)

theorem line_hasDerivAt (x v : R3) :
    HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem radius_line_hasDerivAt (v : R3) (h : 0 < ‖x‖ ^ 2 + ε ^ 2) :
    HasDerivAt (fun t : ℝ ↦ √(‖x + t • v‖ ^ 2 + ε ^ 2))
      (⟪x, v⟫ / √(‖x‖ ^ 2 + ε ^ 2)) 0 := by
  have ht := (line_hasDerivAt x v).norm_sq.add_const (ε ^ 2)
  have hn : ‖x + (0 : ℝ) • v‖ ^ 2 + ε ^ 2 ≠ 0 := by simpa using h.ne'
  convert ht.sqrt hn using 1
  simp only [zero_smul, add_zero]
  ring

theorem along_greenReg (v : R3) (h : 0 < ‖x‖ ^ 2 + ε ^ 2) :
    along v (greenReg ε) x =
      -⟪x, v⟫ / (4 * π * √(‖x‖ ^ 2 + ε ^ 2) ^ 3) := by
  have hd := (greenReg_contDiffAt h).differentiableAt (by norm_num)
  apply (hd.hasFDerivAt.hasLineDerivAt v).unique
  have ht := (radius_line_hasDerivAt v h).const_mul (4 * π)
  have hp : 0 < √(‖x‖ ^ 2 + ε ^ 2) := sqrt_pos.2 h
  have hn : 4 * π * √(‖x + (0 : ℝ) • v‖ ^ 2 + ε ^ 2) ≠ 0 := by
    simp only [zero_smul, add_zero]
    positivity
  unfold HasLineDerivAt greenReg
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div ht hn using 1
  simp only [zero_smul, add_zero]
  field_simp
  ring

theorem along_twice_greenReg (v : R3) (h : 0 < ‖x‖ ^ 2 + ε ^ 2) :
    along v (along v (greenReg ε)) x =
      (3 * ⟪x, v⟫ ^ 2 - ‖v‖ ^ 2 * √(‖x‖ ^ 2 + ε ^ 2) ^ 2) /
      (4 * π * √(‖x‖ ^ 2 + ε ^ 2) ^ 5) := by
  have hd : ContDiffAt ℝ 1 (along v (greenReg ε)) x :=
    ((greenReg_contDiffAt h).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  apply (hd.differentiableAt_one.hasFDerivAt.hasLineDerivAt v).unique
  have he : along v (greenReg ε) =ᶠ[𝓝 x]
      (fun y ↦ -⟪y, v⟫ / (4 * π * √(‖y‖ ^ 2 + ε ^ 2) ^ 3)) := by
    have hc : ContinuousAt (fun y : R3 ↦ ‖y‖ ^ 2 + ε ^ 2) x := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    exact along_greenReg v hy
  refine HasLineDerivAt.congr_of_eventuallyEq ?_ he
  have hu : HasDerivAt (fun t : ℝ ↦ -⟪x + t • v, v⟫) (-‖v‖ ^ 2) 0 := by
    have hinner := ((line_hasDerivAt x v).inner ℝ (hasDerivAt_const (0 : ℝ) v)).neg
    simp at hinner
    exact hinner
  have ht := ((radius_line_hasDerivAt v h).fun_pow 3).const_mul (4 * π)
  have hp : 0 < √(‖x‖ ^ 2 + ε ^ 2) := sqrt_pos.2 h
  have hn : 4 * π * √(‖x + (0 : ℝ) • v‖ ^ 2 + ε ^ 2) ^ 3 ≠ 0 := by
    simp only [zero_smul, add_zero]
    positivity
  unfold HasLineDerivAt
  convert hu.fun_div ht hn using 1
  norm_num
  field_simp
  ring

/-- The trace is taken with the ordinary Euclidean metric. -/
theorem neg_laplacian_greenReg_at (h : 0 < ‖x‖ ^ 2 + ε ^ 2) :
    -(Δ (greenReg ε) x) = source ε x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_sum_along b (greenReg_contDiffAt h)]
  simp_rw [fun i ↦ along_twice_greenReg (b i) h, b.orthonormal.norm_eq_one]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    b.sum_sq_inner_left, Finset.sum_const, nsmul_eq_mul, sq_sqrt h.le]
  unfold source sourceProfile
  norm_num
  ring

theorem neg_laplacian_greenReg (hε : 0 < ε) : -(Δ (greenReg ε)) = source ε :=
  funext fun _ ↦ neg_laplacian_greenReg_at (by positivity)

theorem laplacian_green_of_ne_zero (hx : x ≠ 0) : Δ green x = 0 := by
  have h : 0 < ‖x‖ ^ 2 + (0 : ℝ) ^ 2 := by positivity
  simpa [source, sourceProfile] using neg_laplacian_greenReg_at h

theorem green_harmonicAt (hx : x ≠ 0) : HarmonicAt green x := by
  constructor
  · rw [← greenReg_zero]
    exact greenReg_contDiffAt (by positivity)
  · filter_upwards [eventually_ne_nhds hx] with y hy
    exact laplacian_green_of_ne_zero hy

end SeedCore.V5.B8Delta
