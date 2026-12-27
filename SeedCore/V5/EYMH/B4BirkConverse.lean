import SeedCore.V5.EYMH.B4BirkMass
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Verification tools for explicit exact solutions. This file is used in the
converse direction only. In particular these jet conditions are never assumed
in the Birkhoff theorem.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Axis Filter Topology

def rnPrime (M k r : ℝ) : ℝ := 2 * M / r ^ 2 - 2 * k / r ^ 3

def rnDoublePrime (M k r : ℝ) : ℝ := -4 * M / r ^ 3 + 6 * k / r ^ 4

theorem rn_deriv (M k : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (rn M k) (rnPrime M k r) r := by
  have hi := hasDerivAt_id' r
  have h₁ := (hasDerivAt_const r (2 * M)).div hi hr
  have h₂ := (hasDerivAt_const r k).div (hi.pow 2) (pow_ne_zero 2 hr)
  convert! ((hasDerivAt_const r (1 : ℝ)).sub h₁).add h₂ using 1
  unfold rnPrime
  norm_num
  field_simp
  ring

theorem rn_second (M k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnPrime M k) (rnDoublePrime M k r) r := by
  have hi := hasDerivAt_id' r
  have h₁ := (hasDerivAt_const r (2 * M)).div (hi.pow 2) (pow_ne_zero 2 hr)
  have h₂ := (hasDerivAt_const r (2 * k)).div (hi.pow 3) (pow_ne_zero 3 hr)
  convert! h₁.sub h₂ using 1
  unfold rnDoublePrime
  norm_num
  field_simp
  ring

theorem RN_contDiff {U : Set Plane} (M k : ℝ) (hr : ∀ p ∈ U, 0 < p.2) :
    ContDiffOn ℝ 2 (fun p : Plane => rn M k p.2) U := by
  have h₁ : ContDiffOn ℝ 2 (fun p : Plane => 2 * M / p.2) U :=
    contDiffOn_const.div contDiffOn_snd fun p hp => (hr p hp).ne'
  have h₂ : ContDiffOn ℝ 2 (fun p : Plane => k / p.2 ^ 2) U :=
    contDiffOn_const.div (contDiffOn_snd.pow 2) fun p hp => pow_ne_zero 2 (hr p hp).ne'
  exact (contDiffOn_const.sub h₁).add h₂

namespace Data

variable {z : Data} {M k : ℝ}

/-- Properties checked separately for the reparametrized and null families. -/
structure RNJet (z : Data) (M k : ℝ) : Prop where
  lapse : z.F = rn M k z.rad
  ar : z.A.dr = z.D * rnPrime M k z.rad
  arr : z.A.drr = z.D * rnDoublePrime M k z.rad
  stationary_product : z.X.val * z.A.dt = 0
  xt : z.X.dt = 0
  xr : z.X.dr = 0
  xtr : z.X.dtr = 0
  bt : z.B.dt = 0
  btt : z.B.dtt = 0
  det_r : z.A.dr * z.B.val + z.A.val * z.B.dr = 0

theorem RNJet.curvature (h : z.RNJet M k) (hz : z.Regular) :
    z.K = z.A.drr / 2 := by
  have he : z.K = z.A.drr / 2 +
      ((z.X.val * z.A.dt) * z.B.dr -
      z.A.dr * (z.A.dr * z.B.val + z.A.val * z.B.dr)) / (4 * z.D) := by
    simp only [K, R, CC, trace, C, dg, ddg, block, h.xt, h.xr, h.xtr, h.bt, h.btt, it, ix, F]
    field_simp [hz.lorentz.ne']
    ring
  rw [he, h.stationary_product, h.det_r]
  simp

theorem RNJet.slope (h : z.RNJet M k) (hz : z.Regular) :
    rnPrime M k z.rad = -2 * z.S k := by
  rw [S, h.lapse]
  unfold rnPrime rn
  field_simp [hz.radius.ne']
  ring

theorem RNJet.angular (h : z.RNJet M k) (hz : z.Regular) :
    rnDoublePrime M k z.rad / 2 = 2 * z.S k / z.rad + k / z.rad ^ 4 := by
  rw [S, h.lapse]
  unfold rnDoublePrime rn
  field_simp [hz.radius.ne']
  ring

theorem RNJet.equation (h : z.RNJet M k) (hz : z.Regular) : z.Equation k := by
  have hd := mul_ne_zero two_ne_zero hz.lorentz.ne'
  have h₁ : z.A.dr = z.D * (-2 * z.S k) := by rw [h.ar, h.slope hz]
  have hm : z.Multiple (z.S k) := by
    constructor
    · apply mul_left_cancel₀ hd
      rw [z.H_tt hz, h.xt, neg_mul, h.stationary_product, h₁]
      simp only [g, block]
      ring
    · apply mul_left_cancel₀ hd
      rw [z.H_tr hz, h.bt, h₁]
      simp only [g, block]
      ring
    · apply mul_left_cancel₀ hd
      rw [z.H_rr hz, h.xr, h.bt]
      have h₂ := h.det_r
      rw [h₁] at h₂
      simp only [g, block]
      linear_combination h₂
  apply (z.equation_iff hz k).mpr
  refine ⟨hm, ?_⟩
  rw [h.curvature hz, h.arr, z.trace_multiple hz hm, ← h.angular hz]
  field_simp [hz.lorentz.ne']

end Data

/-- Component extraction on the orbit plane. -/
theorem time_coordinate {f : Plane → ℝ} {p : Plane} {a : ℝ}
    (hf : DifferentiableAt ℝ f p) (hd : HasDerivAt (fun s => f (s, p.2)) a p.1) :
    fderiv ℝ f p et = a :=
  (hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).prodMk
    (hasDerivAt_const p.1 p.2))).unique hd

theorem radial_coordinate {f : Plane → ℝ} {p : Plane} {a : ℝ}
    (hf : DifferentiableAt ℝ f p) (hd : HasDerivAt (fun s => f (p.1, s)) a p.2) :
    fderiv ℝ f p er = a :=
  (hf.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk
    (hasDerivAt_id' p.2))).unique hd

theorem hessian_component {f : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ 2 f p)
    (w : Plane) :
    HasFDerivAt (fun q => fderiv ℝ f q w) ((fderiv ℝ (fderiv ℝ f) p).flip w) p := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  simpa using (hc.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const w p)

theorem second_time_coordinate {f : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ 2 f p)
    (w : Plane) {a : ℝ} (hd : HasDerivAt (fun s => fderiv ℝ f (s, p.2) w) a p.1) :
    fderiv ℝ (fderiv ℝ f) p et w = a := by
  have he := hessian_component hf w
  have h₁ := time_coordinate he.differentiableAt hd
  rw [he.fderiv] at h₁
  exact h₁

theorem second_radial_coordinate {f : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ 2 f p)
    {a : ℝ} (hd : HasDerivAt (fun s => fderiv ℝ f (p.1, s) er) a p.2) :
    fderiv ℝ (fderiv ℝ f) p er er = a := by
  have he := hessian_component hf er
  have h₁ := radial_coordinate he.differentiableAt hd
  rw [he.fderiv] at h₁
  exact h₁

end SeedCore.V5.B4Birk
