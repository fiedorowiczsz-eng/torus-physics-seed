import SeedCore.V5.Green.B8DeltaElectric
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
The half-step matters even when both the source and the observer move.
Strict differentiability controls the increment without any restriction
on how quickly the base point approaches its limit.
-/

set_option autoImplicit false

noncomputable section

open Filter Real Asymptotics
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {h : α → ℝ} {y : α → R3} {x : R3}

theorem moving_half_step {f : R3 → ℝ} (hf : ContDiffAt ℝ 1 f x)
    (hy : Tendsto y l (𝓝 x)) (hh : Tendsto h l (𝓝[>] 0)) (v : R3) :
    Tendsto (fun j ↦ (f (y j + (h j / 2) • v) - f (y j)) / h j)
      l (𝓝 (along v f x / 2)) := by
  let z := fun j ↦ y j + (h j / 2) • v
  have hz : Tendsto z l (𝓝 x) := by
    simpa only [zero_div, zero_smul, add_zero] using
      hy.add (((hh.mono_right nhdsWithin_le_nhds).div_const 2).smul_const v)
  have he : (fun j ↦ z j - y j) =O[l] h := by
    refine IsBigO.of_bound (‖v‖ / 2) (Eventually.of_forall fun j ↦ ?_)
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact le_of_eq (by ring)
  have hs := (hf.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.comp_tendsto
    (hz.prodMk_nhds hy)
  have ht := (hs.trans_isBigO he).tendsto_div_nhds_zero
  have hu := ht.add_const (along v f x / 2)
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [hh.eventually self_mem_nhdsWithin] with j hj
  change 0 < h j at hj
  change (f (z j) - f (y j) - fderiv ℝ f x (z j - y j)) / h j + along v f x / 2 =
    (f (z j) - f (y j)) / h j
  rw [show z j - y j = (h j / 2) • v from add_sub_cancel_left _ _, map_smul,
    smul_eq_mul, along]
  field_simp
  ring

theorem coulombField_half_step (hx : x ≠ 0) (hy : Tendsto y l (𝓝 x))
    (hh : Tendsto h l (𝓝[>] 0)) (a : Fin 3) :
    Tendsto (fun j ↦ (coulombField (y j + (h j / 2) • axes a) a - coulombField (y j) a) / h j)
      l (𝓝 ((‖x‖ ^ 2 - 3 * (x a) ^ 2) / (8 * π * ‖x‖ ^ 5))) := by
  have hp : 0 < ‖x‖ ^ 2 + (0 : ℝ) ^ 2 := by positivity
  have hd : ContDiffAt ℝ 1 (along (axes a) (greenReg 0)) x :=
    ((greenReg_contDiffAt hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have ht := (moving_half_step hd hy hh (axes a)).neg
  rw [along_twice_greenReg _ hp, EuclideanSpace.inner_basisFun_real, axes.orthonormal.norm_eq_one,
    zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (norm_nonneg x), greenReg_zero] at ht
  have hz : Tendsto (fun j ↦ y j + (h j / 2) • axes a) l (𝓝 x) := by
    simpa only [zero_div, zero_smul, add_zero] using
      hy.add (((hh.mono_right nhdsWithin_le_nhds).div_const 2).smul_const (axes a))
  convert ht.congr' ?_ using 2
  · ring
  filter_upwards [hy.eventually (eventually_ne_nhds hx), hz.eventually (eventually_ne_nhds hx)]
    with j h₁ h₂
  rw [coulombField_eq_along h₁, coulombField_eq_along h₂]
  ring

end SeedCore.V5.B8Delta
