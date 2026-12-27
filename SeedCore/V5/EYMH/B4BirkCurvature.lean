import SeedCore.V5.EYMH.B4BirkMetric

/-! Spherical curvature computed from the unreduced four-dimensional tensor. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk.Data

open Axis

variable (z : Data)

/-- Radial Christoffel symbol with its first index raised. -/
def H (i j : Axis) : ℝ := z.ix * z.C t i j + z.F * z.C r i j

theorem H_eq (i j : Axis) :
    z.H i j = sum4 (fun k => z.inv r k * z.C k i j) := by
  simp [H, sum4, inv, block]

def L : ℝ := z.it * z.H t t + 2 * z.ix * z.H t r + z.F * z.H r r

def K : ℝ := z.R t r t r

theorem R_reverse (i j k l : Axis) : z.R i j k l = z.R j i l k := by
  rw [z.R_first i j, z.R_last j i, neg_neg]

theorem R_tutu : z.R t u t u = z.rad * z.H t t := by
  simp [R, CC, trace, H, C, dg, ddg, block]
  ring

theorem R_turu : z.R t u r u = z.rad * z.H t r := by
  simp [R, CC, trace, H, C, dg, ddg, block]
  ring

theorem R_ruru (h : z.Regular) : z.R r u r u = z.rad * z.H r r := by
  simp [R, CC, trace, H, C, dg, ddg, block, iu]
  field_simp [h.radius.ne']
  ring

theorem R_tvtv : z.R t v t v = z.rad * z.s ^ 2 * z.H t t := by
  simp [R, CC, trace, H, C, dg, ddg, block]
  ring

theorem R_tvrv : z.R t v r v = z.rad * z.s ^ 2 * z.H t r := by
  simp [R, CC, trace, H, C, dg, ddg, block]
  ring

theorem R_rvrv (h : z.Regular) : z.R r v r v = z.rad * z.s ^ 2 * z.H r r := by
  simp [R, CC, trace, H, C, dg, ddg, block, iv]
  field_simp [h.radius.ne', h.polar]
  ring

theorem R_uvuv (h : z.Regular) :
    z.R u v u v = z.rad ^ 2 * z.s ^ 2 * (1 - z.F) := by
  simp [R, CC, trace, C, dg, ddg, block, iv]
  field_simp [h.radius.ne', h.polar]
  ring

theorem ric_tt (h : z.Regular) : z.ric t t = z.F * z.K + 2 / z.rad * z.H t t := by
  simp only [ric, trace, R_refl, R_refl_last, add_zero, zero_add, mul_zero]
  rw [z.R_reverse r t r t, z.R_reverse u t u t, z.R_reverse v t v t, z.R_tutu, z.R_tvtv]
  unfold iu iv K
  field_simp [h.radius.ne', h.polar]
  ring

theorem ric_tr (h : z.Regular) : z.ric t r = -z.ix * z.K + 2 / z.rad * z.H t r := by
  simp only [ric, trace, R_refl, R_refl_last, add_zero, zero_add, mul_zero]
  rw [z.R_first r t t r, z.R_reverse u t u r, z.R_reverse v t v r, z.R_turu, z.R_tvrv]
  unfold iu iv K
  field_simp [h.radius.ne', h.polar]
  ring

theorem ric_rr (h : z.Regular) : z.ric r r = z.it * z.K + 2 / z.rad * z.H r r := by
  simp only [ric, trace, R_refl, R_refl_last, add_zero, mul_zero]
  rw [z.R_reverse u r u r, z.R_reverse v r v r, z.R_ruru h, z.R_rvrv h]
  unfold iu iv K
  field_simp [h.radius.ne', h.polar]
  ring

theorem ric_uu (h : z.Regular) : z.ric u u = z.rad * z.L + 1 - z.F := by
  simp only [ric, trace]
  rw [z.R_pair r u t u, z.R_reverse v u v u, z.R_tutu, z.R_turu, z.R_ruru h, z.R_uvuv h,
    z.R_refl]
  unfold iv L
  field_simp [h.radius.ne', h.polar]
  ring

theorem ric_vv (h : z.Regular) :
    z.ric v v = z.s ^ 2 * (z.rad * z.L + 1 - z.F) := by
  simp only [ric, trace]
  rw [z.R_pair r v t v, z.R_tvtv, z.R_tvrv, z.R_rvrv h, z.R_uvuv h, z.R_refl]
  unfold iu L
  field_simp [h.radius.ne']
  ring

theorem ric_tu : z.ric t u = 0 := by
  simp [ric, trace, R, CC, C, dg, ddg, block]

theorem ric_tv : z.ric t v = 0 := by
  simp [ric, trace, R, CC, C, dg, ddg, block]

theorem ric_ru (h : z.Regular) : z.ric r u = 0 := by
  simp only [ric, trace, R, CC, C, dg, ddg, block, iu, iv, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, zero_div]
  field_simp [h.radius.ne', h.polar]
  ring

theorem ric_rv : z.ric r v = 0 := by
  simp [ric, trace, R, CC, C, dg, ddg, block]

theorem ric_uv : z.ric u v = 0 := by
  simp [ric, trace, R, CC, C, dg, ddg, block]

theorem det_inv (h : z.Regular) : z.it * z.F - z.ix ^ 2 = -1 / z.D := by
  unfold it ix F
  field_simp [h.lorentz.ne']
  unfold D
  ring

/-- Scalar curvature before the second derivatives of the base block cancel. -/
theorem scalar_eq (h : z.Regular) :
    z.scalar = -2 * z.K / z.D + 4 / z.rad * z.L + 2 * (1 - z.F) / z.rad ^ 2 := by
  unfold scalar trace
  rw [z.ric_swap r t, z.ric_tt h, z.ric_tr h, z.ric_rr h, z.ric_uu h, z.ric_vv h]
  calc
    _ = 2 * (z.it * z.F - z.ix ^ 2) * z.K + 4 / z.rad * z.L +
        2 * (1 - z.F) / z.rad ^ 2 := by
      unfold iu iv L
      field_simp [h.radius.ne', h.polar]
      ring
    _ = _ := by rw [z.det_inv h]; ring

end SeedCore.V5.B4Birk.Data
