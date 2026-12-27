import SeedCore.L5_SharpCFLAndFermatRay
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Exterior optical radius

The dimensionless longitudinal coordinate is q = n ⟨x,v⟩ / b.  Its radial
inverse is regular even at q = 0. Only the exterior interval is inverted.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology

def scale (q : ℝ) : ℝ := √(1 + q ^ 2)
def weight (q : ℝ) : ℝ := (1 + q ^ 2)⁻¹

theorem scale_sq (q : ℝ) : scale q ^ 2 = 1 + q ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_scale (q : ℝ) : 1 ≤ scale q := by
  unfold scale
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg q])

theorem scale_pos (q : ℝ) : 0 < scale q := lt_of_lt_of_le zero_lt_one (one_le_scale q)

@[simp] theorem scale_zero : scale 0 = 1 := by simp [scale]
@[simp] theorem scale_neg (q : ℝ) : scale (-q) = scale q := by simp [scale]

theorem scale_deriv (q : ℝ) : HasDerivAt scale (q / scale q) q := by
  have h := ((hasDerivAt_pow 2 q).const_add (1 : ℝ)).sqrt (by positivity)
  refine h.congr_deriv ?_
  unfold scale
  norm_num
  ring

theorem weight_pos (q : ℝ) : 0 < weight q := by unfold weight; positivity

theorem weight_eq (q : ℝ) : weight q = 1 / scale q ^ 2 := by
  rw [scale_sq, one_div]; rfl

theorem weight_int : Integrable weight := integrable_inv_one_add_sq

theorem weight_integral : (∫ q, weight q) = π := integral_univ_inv_one_add_sq

def opticalRadius (n : ℝ → ℝ) (r : ℝ) : ℝ := r * n r
def slope (n dn : ℝ → ℝ) (r : ℝ) : ℝ := n r + r * dn r

/-- Smooth exterior with uniformly positive derivative of the optical radius.
The inner cutoff lies strictly on the forbidden side of the impact barrier. -/
structure Outer (n dn : ℝ → ℝ) (b : ℝ) where
  cut : ℝ
  lo : ℝ
  hi : ℝ
  hb : 0 < b
  hcut : 0 < cut
  hlo : 0 < lo
  deriv : ∀ r, cut ≤ r → HasDerivAt n (dn r) r
  cont : ContinuousOn dn (Ici cut)
  indexBounds : ∀ r, cut ≤ r → lo ≤ n r ∧ n r ≤ hi
  slopeBounds : ∀ r, cut ≤ r → lo ≤ slope n dn r ∧ slope n dn r ≤ hi
  edge : opticalRadius n cut < b

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

theorem hi_pos : 0 < E.hi :=
  E.hlo.trans_le ((E.indexBounds E.cut le_rfl).1.trans (E.indexBounds E.cut le_rfl).2)

theorem n_pos {r : ℝ} (hr : E.cut ≤ r) : 0 < n r :=
  E.hlo.trans_le (E.indexBounds r hr).1

theorem slope_pos {r : ℝ} (hr : E.cut ≤ r) : 0 < slope n dn r :=
  E.hlo.trans_le (E.slopeBounds r hr).1

theorem opt_deriv {r : ℝ} (hr : E.cut ≤ r) :
    HasDerivAt (opticalRadius n) (slope n dn r) r := by
  refine ((hasDerivAt_id r).mul (E.deriv r hr)).congr_deriv ?_
  simp only [one_mul, id_eq, slope]

theorem opt_cont : ContinuousOn (opticalRadius n) (Ici E.cut) :=
  fun _ hr => (E.opt_deriv hr).continuousAt.continuousWithinAt

theorem opt_strict : StrictMonoOn (opticalRadius n) (Ici E.cut) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) E.opt_cont
  intro r hr
  have h : E.cut ≤ r := interior_subset hr
  rw [(E.opt_deriv h).deriv]
  exact E.slope_pos h

theorem opt_onto : Ici (opticalRadius n E.cut) ⊆ opticalRadius n '' Ici E.cut := by
  apply intermediate_value_Ici E.opt_cont
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [eventually_ge_atTop E.cut, eventually_ge_atTop (A / E.lo)] with r hr h
  exact ((div_le_iff₀ E.hlo).mp h).trans
    (mul_le_mul_of_nonneg_left (E.indexBounds r hr).1 (E.hcut.le.trans hr))

/-- The selected inverse is used only for arguments at least b. -/
def invR : ℝ → ℝ := Function.invFunOn (opticalRadius n) (Ici E.cut)

theorem inv_spec {z : ℝ} (hz : opticalRadius n E.cut ≤ z) :
    E.cut ≤ E.invR z ∧ opticalRadius n (E.invR z) = z :=
  Function.invFunOn_pos (E.opt_onto hz)

theorem inv_left {r : ℝ} (hr : E.cut ≤ r) : E.invR (opticalRadius n r) = r :=
  E.opt_strict.injOn.leftInvOn_invFunOn hr

theorem inv_strict : StrictMonoOn E.invR (Ici (opticalRadius n E.cut)) := by
  intro u hu v hv huv
  obtain ⟨hu₁, hu₂⟩ := E.inv_spec hu
  obtain ⟨hv₁, hv₂⟩ := E.inv_spec hv
  apply (E.opt_strict.lt_iff_lt hu₁ hv₁).mp
  rwa [hu₂, hv₂]

theorem inv_gt {z : ℝ} (hz : opticalRadius n E.cut < z) : E.cut < E.invR z := by
  obtain ⟨h₁, h₂⟩ := E.inv_spec hz.le
  apply (E.opt_strict.lt_iff_lt self_mem_Ici h₁).mp
  rwa [h₂]

theorem inv_cont {z : ℝ} (hz : opticalRadius n E.cut < z) : ContinuousAt E.invR z := by
  refine E.inv_strict.continuousAt_of_image_mem_nhds (Ici_mem_nhds hz) ?_
  refine mem_of_superset (Ici_mem_nhds (E.inv_gt hz)) ?_
  exact fun r hr => ⟨opticalRadius n r, E.opt_strict.monotoneOn self_mem_Ici hr hr,
    E.inv_left hr⟩

def radius (q : ℝ) : ℝ := E.invR (b * scale q)

theorem radius_gt (q : ℝ) : E.cut < E.radius q :=
  E.inv_gt (E.edge.trans_le (le_mul_of_one_le_right E.hb.le (one_le_scale q)))

theorem radius_pos (q : ℝ) : 0 < E.radius q := E.hcut.trans (E.radius_gt q)

theorem radial_eq (q : ℝ) : opticalRadius n (E.radius q) = b * scale q :=
  (E.inv_spec (E.edge.le.trans (le_mul_of_one_le_right E.hb.le (one_le_scale q)))).2

theorem radial_sq (q : ℝ) : (E.radius q * n (E.radius q)) ^ 2 = b ^ 2 * (1 + q ^ 2) := by
  change (opticalRadius n (E.radius q)) ^ 2 = _
  rw [E.radial_eq, mul_pow, scale_sq]

theorem radius_cont : Continuous E.radius := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have h := E.edge.trans_le (le_mul_of_one_le_right E.hb.le (one_le_scale q))
  exact (E.inv_cont h).comp (f := fun t => b * scale t) ((scale_deriv q).continuousAt.const_mul b)

theorem radius_deriv (q : ℝ) : HasDerivAt E.radius
    (b * (q / scale q) / slope n dn (E.radius q)) q :=
  HasDerivAt.of_comp_left E.radius_cont.continuousAt (E.opt_deriv (E.radius_gt q).le)
    ((scale_deriv q).const_mul b) (E.slope_pos (E.radius_gt q).le).ne'
    (Eventually.of_forall E.radial_eq)

@[simp] theorem radius_neg (q : ℝ) : E.radius (-q) = E.radius q := by simp [radius]

theorem turn_eq : opticalRadius n (E.radius 0) = b := by simp [E.radial_eq]

theorem turn_unique {r : ℝ} (hr : E.cut ≤ r) (he : opticalRadius n r = b) :
    r = E.radius 0 :=
  E.opt_strict.injOn hr (E.radius_gt 0).le (he.trans E.turn_eq.symm)

theorem turn_lt {q : ℝ} (hq : q ≠ 0) : E.radius 0 < E.radius q := by
  apply (E.opt_strict.lt_iff_lt (E.radius_gt 0).le (E.radius_gt q).le).mp
  rw [E.turn_eq, E.radial_eq]
  have h : 1 < scale q := by nlinarith [E.hb, scale_sq q, one_le_scale q, sq_pos_of_ne_zero hq]
  exact lt_mul_of_one_lt_right E.hb h

theorem index_cont : Continuous (fun q => n (E.radius q)) :=
  continuous_iff_continuousAt.mpr fun q =>
    (E.deriv _ (E.radius_gt q).le).continuousAt.comp E.radius_cont.continuousAt

theorem dn_cont : Continuous (fun q => dn (E.radius q)) :=
  continuous_iff_continuousAt.mpr fun q =>
    (E.cont.continuousAt (Ici_mem_nhds (E.radius_gt q))).comp E.radius_cont.continuousAt

theorem slope_cont : Continuous (fun q => slope n dn (E.radius q)) :=
  E.index_cont.add (E.radius_cont.mul E.dn_cont)

/-- Dimensionless exact factor, evaluated on the outer solution of r n = b √(1+q²). -/
def gain (q : ℝ) : ℝ :=
  -(E.radius q * dn (E.radius q)) / slope n dn (E.radius q)

def kernel (q : ℝ) : ℝ := weight q * E.gain q

def angle : ℝ := ∫ q, E.kernel q

theorem gain_add_one (q : ℝ) : E.gain q + 1 = n (E.radius q) / slope n dn (E.radius q) := by
  have hd := E.slope_pos (E.radius_gt q).le
  unfold gain
  rw [← div_self hd.ne', ← add_div]
  unfold slope
  ring

theorem gain_cont : Continuous E.gain :=
  (E.radius_cont.mul E.dn_cont).neg.div E.slope_cont
    (fun q => (E.slope_pos (E.radius_gt q).le).ne')

theorem kernel_cont : Continuous E.kernel := by
  have hw : Continuous weight :=
    (continuous_const.add (continuous_id.pow 2) : Continuous (fun q : ℝ => 1 + q ^ 2)).inv₀
      (fun q => (show (0 : ℝ) < 1 + q ^ 2 by positivity).ne')
  exact hw.mul E.gain_cont

@[simp] theorem kernel_neg (q : ℝ) : E.kernel (-q) = E.kernel q := by
  simp [kernel, weight, gain]

theorem kernel_integrable : Integrable E.kernel := by
  refine (weight_int.mul_const (E.hi / E.lo + 1)).mono' E.kernel_cont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun q => ?_
  rw [Real.norm_eq_abs, kernel, abs_mul, abs_of_pos (weight_pos q)]
  apply mul_le_mul_of_nonneg_left _ (weight_pos q).le
  have h := (E.radius_gt q).le
  have hlow := div_nonneg (E.n_pos h).le (E.slope_pos h).le
  have hhigh := div_le_div₀ E.hi_pos.le (E.indexBounds _ h).2 E.hlo (E.slopeBounds _ h).1
  rw [← E.gain_add_one] at hlow hhigh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Outer

end SeedCore.V5.B5Bend
