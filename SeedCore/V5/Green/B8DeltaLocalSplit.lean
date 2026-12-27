import SeedCore.V5.Green.B8DeltaProduct
import SeedCore.V5.Green.B8DeltaWeak

/-!
Separate the Coulomb singularity from a globally smooth tail. The
Laplacian of the tail is a compactly supported C² function of mass −1.
The identity for the singular part permits noncompact C² tests.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter InnerProductSpace Laplacian Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {R : ℝ} {x : R3} {f : R3 → ℝ}

def outerKernel (R : ℝ) (x : R3) := (1 - cutoff R x) * green x

def localPole (R : ℝ) := green - outerKernel R

def shellSource (R : ℝ) := Δ (outerKernel R)

theorem green_smoothAt (hx : x ≠ 0) {n : ℕ∞} : ContDiffAt ℝ n green x := by
  exact ContDiffAt.fun_div (f := fun _ : R3 ↦ (1 : ℝ))
    (g := fun y : R3 ↦ 4 * π * ‖y‖) contDiffAt_const
    (contDiffAt_const.mul (contDiffAt_norm ℝ hx)) (by positivity)

theorem outerKernel_zero (hR : 0 < R) (hx : ‖x‖ < R) :
    outerKernel R =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [outerKernel, cutoff_one hR (le_of_lt hy), sub_self, zero_mul]

theorem outerKernel_green (hR : 0 < R) (hx : 2 * R < ‖x‖) :
    outerKernel R =ᶠ[𝓝 x] green := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  rw [outerKernel, cutoff_zero hR (le_of_lt hy), sub_zero, one_mul]

theorem outerKernel_contDiff (hR : 0 < R) : ContDiff ℝ 4 (outerKernel R) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (outerKernel_zero hR (by simpa using hR))
  · exact (contDiffAt_const.sub (cutoff_smooth R).contDiffAt).mul (green_smoothAt hx (n := 4))

theorem laplacian_contDiff_two (hf : ContDiff ℝ 4 f) : ContDiff ℝ 2 (Δ f) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : Δ f = fun x ↦ ∑ i, along (b i) (along (b i) f) x := by
    funext x
    exact laplacian_eq_sum_along b (hf.of_le (by norm_num)).contDiffAt
  have hd (v : R3) : ContDiff ℝ 2 (along v (along v f)) := by
    have hu : ContDiff ℝ 3 (along v f) :=
      (hf.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
    exact (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  rw [he]
  simp only [Fin.sum_univ_three]
  exact ((hd _).add (hd _)).add (hd _)

theorem shellSource_contDiff (hR : 0 < R) : ContDiff ℝ 2 (shellSource R) :=
  laplacian_contDiff_two (outerKernel_contDiff hR)

theorem shellSource_inner (hR : 0 < R) (hx : ‖x‖ < R) : shellSource R x = 0 := by
  have he := (laplacian_congr_nhds (outerKernel_zero hR hx)).eq_of_nhds
  simpa only [shellSource, laplacian_const, Pi.zero_apply] using he

theorem shellSource_outer (hR : 0 < R) (hx : 2 * R < ‖x‖) : shellSource R x = 0 := by
  have hn := norm_pos_iff.mp (by linarith : 0 < ‖x‖)
  exact (laplacian_congr_nhds (outerKernel_green hR hx)).eq_of_nhds.trans
    (laplacian_green_of_ne_zero hn)

theorem shellSource_compact (hR : 0 < R) : HasCompactSupport (shellSource R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R))
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h ↦ hy (shellSource_outer hR h)

theorem localPole_inner (hR : 0 < R) (hx : ‖x‖ < R) : localPole R x = green x := by
  rw [localPole, Pi.sub_apply, (outerKernel_zero hR hx).eq_of_nhds, sub_zero]

theorem localPole_outer (hR : 0 < R) (hx : 2 * R < ‖x‖) : localPole R x = 0 := by
  rw [localPole, Pi.sub_apply, (outerKernel_green hR hx).eq_of_nhds, sub_self]

theorem localPole_integrable (hR : 0 < R) : Integrable (localPole R) volume := by
  have he : localPole R = fun y ↦ green y • cutoff R y := by
    funext y
    rw [localPole, Pi.sub_apply, outerKernel, smul_eq_mul]
    ring
  rw [he]
  exact integrable_green_smul (cutoff_smooth R).continuous (cutoff_compact hR)

theorem localPole_test_compact (hR : 0 < R) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    (∫ y, localPole R y * (-(Δ f y))) = f 0 + ∫ y, shellSource R y * f y := by
  have hd : ContDiff ℝ 2 (outerKernel R) := (outerKernel_contDiff hR).of_le (by norm_num)
  have he := integral_smul_laplacian (μ := volume) hd hf hc
  have hz := integral_green_neg_laplacian hf hc
  have hi := integrable_green_neg_laplacian hf hc
  have hu := integrable_smul_test (μ := volume) hd.continuous
    (laplacian_continuous hf).neg (laplacian_compact hc).neg
  simp only [smul_eq_mul, Pi.neg_apply] at he hz hi hu
  simp only [localPole, Pi.sub_apply, sub_mul]
  rw [integral_sub hi hu, hz]
  simp only [mul_neg, integral_neg, he, sub_neg_eq_add, shellSource]

theorem localPole_test (hR : 0 < R) (hf : ContDiff ℝ 2 f) :
    (∫ y, localPole R y * (-(Δ f y))) = f 0 + ∫ y, shellSource R y * f y := by
  let g := cutoff (3 * R) * f
  have hr : 0 < 3 * R := by positivity
  have hd : ContDiff ℝ 2 g := ((cutoff_smooth _).of_le (by norm_num)).mul hf
  have hc : HasCompactSupport g := (cutoff_compact hr).mul_right
  have he (y : R3) (hy : ‖y‖ ≤ 2 * R) : g =ᶠ[𝓝 y] f := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖y‖ < 3 * R by linarith))] with z hz
    rw [show g z = cutoff (3 * R) z * f z from rfl, cutoff_one hr (le_of_lt hz), one_mul]
  have h₁ (y : R3) : localPole R y * (-(Δ f y)) = localPole R y * (-(Δ g y)) := by
    by_cases hy : ‖y‖ ≤ 2 * R
    · rw [(laplacian_congr_nhds (he y hy)).eq_of_nhds]
    · rw [localPole_outer hR (lt_of_not_ge hy), zero_mul, zero_mul]
  have h₂ (y : R3) : shellSource R y * f y = shellSource R y * g y := by
    by_cases hy : ‖y‖ ≤ 2 * R
    · rw [(he y hy).eq_of_nhds]
    · rw [shellSource_outer hR (lt_of_not_ge hy), zero_mul, zero_mul]
  simp_rw [h₁, h₂]
  rw [localPole_test_compact hR hd hc, (he 0 (by rw [norm_zero]; positivity)).eq_of_nhds]

theorem integral_shellSource (hR : 0 < R) : (∫ y, shellSource R y) = -1 := by
  have he := localPole_test hR (f := fun _ ↦ 1) contDiff_const
  simp at he
  linarith

end SeedCore.V5.B8Delta
