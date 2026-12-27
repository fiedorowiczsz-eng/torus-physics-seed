import SeedCore.V5.Optics.B5RayRadial
import Mathlib.Analysis.Calculus.DSlope

/-!
Regularity at the centre for a radial vector field of the form
G(x) = a(‖x‖) x, where r a(r) = g(r), g(0) = 0 and g is C¹. Its derivative
is close in operator norm to the scalar map a(‖x‖) I. No differentiability
of a at zero is needed.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a g : ℝ → ℝ} {x : E}

def radialField (a : ℝ → ℝ) (x : E) : E := a ‖x‖ • x

omit [InnerProductSpace ℝ E] in
theorem norm_tendsto_zero : Tendsto (fun p : E => ‖p‖) (𝓝 (0 : E)) (𝓝 0) := by
  simpa only [norm_zero] using continuous_norm.tendsto (0 : E)

/-- Multiplication by the position cancels the apparent singularity. -/
theorem radialField_derivative_zero (ha : ContinuousAt a 0) :
    HasFDerivAt (radialField a) (a 0 • ContinuousLinearMap.id ℝ E) (0 : E) := by
  have hc : Tendsto (fun p : E => ‖a ‖p‖ - a 0‖) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using
      ((ha.tendsto.comp (norm_tendsto_zero (E := E))).sub
        (tendsto_const_nhds (x := a 0))).norm
  apply hasFDerivAt_iff_tendsto.mpr
  refine squeeze_zero (fun p => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ hc
  intro p
  simp only [radialField, smul_zero, sub_zero, smul_apply,
    ContinuousLinearMap.id_apply, ← sub_smul, norm_smul]
  by_cases hp : p = 0
  · simp [hp]
  · rw [mul_comm ‖a ‖p‖ - a 0‖, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hp)]

set_option maxHeartbeats 650000 in
/-- Directional evaluation of the derivative off the centre. -/
theorem radialField_fderiv_apply (hx : x ≠ 0) (ha : DifferentiableAt ℝ a ‖x‖) (v : E) :
    fderiv ℝ (radialField a) x v =
      a ‖x‖ • v + (deriv a ‖x‖ * (⟪x, v⟫ / ‖x‖)) • x := by
  have hnorm : DifferentiableAt ℝ (fun p : E => ‖p‖) x :=
    (contDiffAt_norm ℝ (n := 1) hx).differentiableAt one_ne_zero
  have hf : DifferentiableAt ℝ (radialField a) x := (ha.comp x hnorm).smul differentiableAt_id
  let L : ℝ → E := fun t => x + t • v
  have hL : HasDerivAt L v 0 := by
    simpa only [L, id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have he : L 0 = x := by simp [L]
  have hF : DifferentiableAt ℝ (radialField a) (L 0) := by rwa [he]
  have hA : DifferentiableAt ℝ a ‖L 0‖ := by rwa [he]
  have hs := (hA.hasDerivAt.comp 0 (norm_hasDerivAt hL (by rwa [he]))).smul hL
  have ht := hF.hasFDerivAt.comp_hasDerivAt 0 hL
  have h : fderiv ℝ (radialField a) (L 0) v =
      a ‖L 0‖ • v + (deriv a ‖L 0‖ * (⟪L 0, v⟫ / ‖L 0‖)) • L 0 := ht.unique hs
  rwa [he] at h

theorem dslope_product_derivative (hg : ∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ g r) (hg₀ : g 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    deriv g r - dslope g 0 r = deriv (dslope g 0) r * r := by
  have ha := (differentiableAt_dslope_of_ne hr.ne').mpr (hg r hr.le)
  have he : id * dslope g 0 = g := by
    funext u
    simpa only [Pi.mul_apply, id_eq, sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hg₀ u
  have hd := (hasDerivAt_id r).mul ha.hasDerivAt
  rw [he] at hd
  rw [hd.deriv, id_eq]
  ring

/-- Operator norm control by the difference of radial and transverse slopes. -/
theorem radialField_fderiv_bound (hg : ∀ r : ℝ, 0 ≤ r → DifferentiableAt ℝ g r) (hg₀ : g 0 = 0) (x : E) :
    ‖fderiv ℝ (radialField (dslope g 0)) x - dslope g 0 ‖x‖ • ContinuousLinearMap.id ℝ E‖ ≤
      ‖deriv g ‖x‖ - dslope g 0 ‖x‖‖ := by
  by_cases hx : x = 0
  · subst x
    rw [(radialField_derivative_zero (continuousAt_dslope_same.mpr (hg 0 le_rfl))).fderiv,
      norm_zero, sub_self, norm_zero]
    exact norm_nonneg _
  have hr := norm_ne_zero_iff.mpr hx
  have ha := (differentiableAt_dslope_of_ne hr).mpr (hg ‖x‖ (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro v
  have hinner : ‖⟪x, v⟫ / ‖x‖‖ ≤ ‖v‖ := by
    rw [norm_div, norm_norm, div_le_iff₀ (norm_pos_iff.mpr hx), mul_comm ‖v‖, Real.norm_eq_abs]
    exact abs_real_inner_le_norm x v
  rw [sub_apply, radialField_fderiv_apply hx ha,
    smul_apply, ContinuousLinearMap.id_apply, add_sub_cancel_left,
    dslope_product_derivative hg hg₀ (norm_pos_iff.mpr hx), norm_smul, norm_mul, norm_mul, norm_norm]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hinner (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The derivative extends continuously to the centre, where it is g′(0) I. -/
theorem radialField_continuousAt_fderiv_zero (hg : ∀ r : ℝ, 0 ≤ r → ContDiffAt ℝ 1 g r)
    (hg₀ : g 0 = 0) :
    ContinuousAt (fderiv ℝ (radialField (dslope g 0) : E → E)) (0 : E) := by
  have hd (r : ℝ) (hr : 0 ≤ r) := (hg r hr).differentiableAt one_ne_zero
  have hc : ContinuousAt (deriv g) 0 :=
    ((hg 0 le_rfl).derivWithin (m := 0) (by simp)).continuousAt
  have ha := continuousAt_dslope_same.mpr (hd 0 le_rfl)
  have h₁ := ha.tendsto.comp (norm_tendsto_zero (E := E))
  have h₂ := hc.tendsto.comp (norm_tendsto_zero (E := E))
  have hb : Tendsto (fun p : E => ‖deriv g ‖p‖ - dslope g 0 ‖p‖‖) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, dslope_same, sub_self, norm_zero] using (h₂.sub h₁).norm
  have hzero : Tendsto (fun p : E => fderiv ℝ (radialField (dslope g 0)) p -
      dslope g 0 ‖p‖ • ContinuousLinearMap.id ℝ E) (𝓝 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (radialField_fderiv_bound hd hg₀) hb)
  have hlim := hzero.add (h₁.smul (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E)))
  rw [ContinuousAt, (radialField_derivative_zero ha).fderiv]
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hlim

end SeedCore.V5.B5Ray
