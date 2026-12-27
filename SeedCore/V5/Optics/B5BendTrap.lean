import SeedCore.V5.Optics.B5BendBranch
import SeedCore.L5_UnifiedEYMHPlebanski
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth positive normalized medium with a trapped Fermat ray

Positivity and smoothness alone do not imply the existence of asymptotic
directions for every ray. This example has no pole, even at the centre.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend.Trap

open Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

def lens (r : ℝ) : ℝ := 1 + 4 / (1 + r ^ 2) ^ 2
def grad (r : ℝ) : ℝ := -16 * r / (1 + r ^ 2) ^ 3

theorem smooth : ContDiff ℝ ⊤ lens := by
  unfold lens
  exact contDiff_const.add (contDiff_const.div
    ((contDiff_const.add (contDiff_id.pow 2)).pow 2)
    (fun r => (show (0 : ℝ) < (1 + r ^ 2) ^ 2 by positivity).ne'))

theorem plane_smooth :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => lens (√(p.1 ^ 2 + p.2 ^ 2))) := by
  have he (p : ℝ × ℝ) : lens (√(p.1 ^ 2 + p.2 ^ 2)) =
      1 + 4 / (1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by rw [lens, Real.sq_sqrt (by positivity)]
  simp_rw [he]
  exact contDiff_const.add (contDiff_const.div
    ((contDiff_const.add ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).pow 2)
    (fun p => (show (0 : ℝ) < (1 + (p.1 ^ 2 + p.2 ^ 2)) ^ 2 by positivity).ne'))

theorem positive (r : ℝ) : 0 < lens r := by unfold lens; positivity

theorem normalized : Tendsto lens atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hs : Tendsto (fun r : ℝ => (1 + r ^ 2) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht
  have h : Tendsto (fun r : ℝ => 4 / (1 + r ^ 2) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  simpa only [add_zero] using! h.const_add (1 : ℝ)

theorem lens_deriv (r : ℝ) : HasDerivAt lens (grad r) r := by
  have h := ((hasDerivAt_pow 2 r).const_add (1 : ℝ)).pow 2
  have hp : (1 + r ^ 2) ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_const r (4 : ℝ)).div h hp).const_add 1).congr_deriv ?_
  unfold grad
  norm_num
  field_simp
  ring

theorem critical : lens 1 = 2 ∧ grad 1 = -2 ∧ slope lens grad 1 = 0 := by
  norm_num [slope, lens, grad]

theorem circular : IsFermatSphericalRay lens grad sin cos cos (fun s => -sin s) := by
  intro s
  have he (t : ℝ) : lens (√(sin t ^ 2 + cos t ^ 2)) = 2 := by
    rw [Real.sin_sq_add_cos_sq, Real.sqrt_one, critical.1]
  dsimp only
  simp_rw [he, Real.sin_sq_add_cos_sq, Real.sqrt_one, critical.2.1]
  refine ⟨zero_lt_one, by norm_num, Real.hasDerivAt_sin s, Real.hasDerivAt_cos s, ?_, ?_⟩
  · refine ((Real.hasDerivAt_cos s).const_mul 2).congr_deriv ?_
    ring
  · refine ((Real.hasDerivAt_sin s).neg.const_mul 2).congr_deriv ?_
    ring

theorem circular_data (s : ℝ) :
    √(sin s ^ 2 + cos s ^ 2) = 1 ∧ cos s ^ 2 + (-sin s) ^ 2 = 1 ∧
    opticalAngularMomentum lens sin cos cos (fun t => -sin t) s = -2 := by
  rw [opticalAngularMomentum, Real.sin_sq_add_cos_sq, Real.sqrt_one, critical.1]
  refine ⟨rfl, by rw [neg_sq, add_comm, Real.sin_sq_add_cos_sq], ?_⟩
  linear_combination -2 * Real.sin_sq_add_cos_sq s

def turnRate (s : ℝ) : ℝ :=
  (-sin s) * deriv cos s - cos s * deriv (fun t => -sin t) s

theorem full_turn : turnRate = fun _ => 1 := by
  funext s
  have hd : deriv (fun t => -sin t) s = -cos s := (Real.hasDerivAt_sin s).neg.deriv
  rw [turnRate, Real.deriv_cos, hd]
  linear_combination Real.sin_sq_add_cos_sq s

theorem unbounded_deflection :
    ¬ Integrable turnRate ∧ Tendsto (fun R : ℝ => ∫ s in (-R)..R, turnRate s) atTop atTop := by
  rw [full_turn]
  constructor
  · simp [integrable_const_iff, isFiniteMeasure_iff]
  · simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add]
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact le_add_of_nonneg_right hx


open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_UnifiedEYMHPlebanski

/-- A two-ended escaping trajectory must attain a turning radius. This necessary
condition uses no monotonicity of the optical radius or decay of the gradient. -/
theorem escape_forces_turn {n dn x y vx vy : ℝ → ℝ} {b : ℝ}
    (hRay : IsFermatSphericalRay n dn x y vx vy)
    (hu : ∀ s, vx s ^ 2 + vy s ^ 2 = 1) (hL : opticalAngularMomentum n x y vx vy 0 = -b)
    (hbot : Tendsto (fun s => √(x s ^ 2 + y s ^ 2)) atBot atTop)
    (htop : Tendsto (fun s => √(x s ^ 2 + y s ^ 2)) atTop atTop) :
    ∃ t, opticalRadius n (√(x t ^ 2 + y t ^ 2)) ^ 2 = b ^ 2 := by
  let r := fun t => √(x t ^ 2 + y t ^ 2)
  have hd (t : ℝ) : HasDerivAt r ((x t * vx t + y t * vy t) / r t) t := by
    obtain ⟨hr, _, hx, hy, _, _⟩ := hRay t
    have hp : x t ^ 2 + y t ^ 2 ≠ 0 := (Real.sqrt_pos.mp hr).ne'
    refine (((hx.pow 2).add (hy.pow 2)).sqrt hp).congr_deriv ?_
    unfold r
    norm_num
    ring
  have hc : Continuous r := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he : Tendsto r (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact hbot.sup htop
  obtain ⟨s, hs⟩ := hc.exists_forall_le he
  have hmin : IsLocalMin r s := Eventually.of_forall hs
  have hz : x s * vx s + y s * vy s = 0 :=
    (div_eq_zero_iff.mp (hmin.hasDerivAt_eq_zero (hd s))).resolve_right (hRay s).1.ne'
  have hmoment : n (r s) * (x s * vy s - y s * vx s) = -b :=
    (fermat_bouguer_conserved hRay s 0).trans hL
  have hcross : (x s * vy s - y s * vx s) ^ 2 = r s ^ 2 := by
    have heq : r s ^ 2 = x s ^ 2 + y s ^ 2 := Real.sq_sqrt (by positivity)
    rw [heq]
    linear_combination (x s ^ 2 + y s ^ 2) * hu s - (x s * vx s + y s * vy s) * hz
  refine ⟨s, ?_⟩
  change (r s * n (r s)) ^ 2 = b ^ 2
  rw [mul_pow, ← hcross, mul_comm, ← mul_pow, hmoment, neg_sq]

/-- At b = 4M the PPN γ=1 index has no turning radius outside its pole. -/
theorem ppn_above_four {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    (4 * M) ^ 2 < opticalRadius (fun t => opticalIndex 1 (-M / t)) r ^ 2 := by
  have hp : 0 < r := by linarith
  have hm : 0 < r - 2 * M := by linarith
  have h : (1 - 2 * 1 * (-M / r)) / (1 + 2 * (-M / r)) =
      (r + 2 * M) / (r - 2 * M) := by
    rw [show 1 - 2 * 1 * (-M / r) = (r + 2 * M) / r by field_simp; ring,
      show 1 + 2 * (-M / r) = (r - 2 * M) / r by field_simp; ring,
      div_div_div_cancel_right₀ hp.ne']
  change (4 * M) ^ 2 < (r * opticalIndex 1 (-M / r)) ^ 2
  rw [mul_pow r, opticalIndex, h,
    Real.sq_sqrt (div_pos (show 0 < r + 2 * M by linarith) hm).le]
  have hlow : 4 * M < r + 2 * M := by linarith
  refine lt_trans (pow_lt_pow_left₀ hlow (by positivity) (by decide : 2 ≠ 0)) ?_
  rw [← mul_div_assoc, lt_div_iff₀ hm]
  nlinarith [mul_pos (sq_pos_of_pos hM) (show 0 < r + 2 * M by linarith)]

/-- The v4 weak-field condition suffices for the straight integral. The very
same impact can preclude every exterior two-ended orbit of the ray equation. -/
theorem ppn_four_counterexample {M : ℝ} (hM : 0 < M) :
    Integrable (deflectionFullIntegrand 1 M (4 * M)) ∧
    ¬ ∃ x y vx vy : ℝ → ℝ,
      IsFermatSphericalRay (fun r => opticalIndex 1 (-M / r)) (opticalIndexRadialDeriv 1 M)
        x y vx vy ∧
      (∀ s, 2 * M < √(x s ^ 2 + y s ^ 2)) ∧ (∀ s, vx s ^ 2 + vy s ^ 2 = 1) ∧
      opticalAngularMomentum (fun r => opticalIndex 1 (-M / r)) x y vx vy 0 = -(4 * M) ∧
      Tendsto (fun s => √(x s ^ 2 + y s ^ 2)) atBot atTop ∧
      Tendsto (fun s => √(x s ^ 2 + y s ^ 2)) atTop atTop := by
  refine ⟨deflectionFullIntegrand_integrable (by norm_num) hM.le (by positivity) le_rfl, ?_⟩
  rintro ⟨x, y, vx, vy, he, hout, hu, hl, h₁, h₂⟩
  obtain ⟨s, hs⟩ := escape_forces_turn he hu hl h₁ h₂
  exact (ppn_above_four hM (hout s)).ne hs.symm

/-- The areal radius associated with the isotropic radius r. -/
def areaRadius (M r : ℝ) : ℝ := r * (1 + M / (2 * r)) ^ 2

theorem schw_factorization {M r : ℝ} (hr : 0 < r) (hout : M < 2 * r) :
    (opticalRadius (schwIndex M) r ^ 2 - 27 * M ^ 2) * (areaRadius M r - 2 * M) =
      (areaRadius M r - 3 * M) ^ 2 * (areaRadius M r + 6 * M) := by
  have hp : 0 < 1 - M / (2 * r) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hout)
  have he : areaRadius M r - 2 * M = r * (1 - M / (2 * r)) ^ 2 := by
    unfold areaRadius
    field_simp
    ring
  have h : opticalRadius (schwIndex M) r ^ 2 * (areaRadius M r - 2 * M) =
      areaRadius M r ^ 3 := by
    rw [opticalRadius, schwIndex_explicit, he, mul_pow, div_pow]
    unfold areaRadius
    rw [show ∀ x y z : ℝ, x * y * (z * (1 - M / (2 * r)) ^ 2) =
      x * z * (y * (1 - M / (2 * r)) ^ 2) by intros; ring,
      div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]
    ring
  linear_combination h

theorem schw_photon_bound {M r : ℝ} (hM : 0 < M) (hout : M < 2 * r) :
    27 * M ^ 2 ≤ opticalRadius (schwIndex M) r ^ 2 ∧
    (opticalRadius (schwIndex M) r ^ 2 = 27 * M ^ 2 ↔ areaRadius M r = 3 * M) := by
  have hr : 0 < r := by linarith
  have ha : 0 < areaRadius M r := by unfold areaRadius; positivity
  have hh : 0 < areaRadius M r - 2 * M := by
    rw [show areaRadius M r - 2 * M = r * (1 - M / (2 * r)) ^ 2 by
      unfold areaRadius; field_simp; ring]
    exact mul_pos hr (sq_pos_of_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr hout)))
  have hp : 0 < areaRadius M r + 6 * M := by linarith
  have he := schw_factorization hr hout
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hh
    rw [he]
    exact mul_nonneg (sq_nonneg _) hp.le
  · rw [← sub_eq_zero, ← mul_eq_zero_iff_right hh.ne', he, mul_eq_zero,
      or_iff_left hp.ne', sq_eq_zero_iff, sub_eq_zero]

theorem schw_no_escape {M b : ℝ} (hM : 0 < M) (hb : b ^ 2 < 27 * M ^ 2)
    {x y vx vy : ℝ → ℝ} (he : IsFermatSphericalRay (schwIndex M) (schwIndexRadialDeriv M)
      x y vx vy) (hout : ∀ s, M < 2 * √(x s ^ 2 + y s ^ 2))
    (hu : ∀ s, vx s ^ 2 + vy s ^ 2 = 1)
    (hl : opticalAngularMomentum (schwIndex M) x y vx vy 0 = -b) :
    ¬ (Tendsto (fun s => √(x s ^ 2 + y s ^ 2)) atBot atTop ∧
      Tendsto (fun s => √(x s ^ 2 + y s ^ 2)) atTop atTop) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨s, hs⟩ := escape_forces_turn he hu hl h₁ h₂
  exact (hb.trans_le (schw_photon_bound hM (hout s)).1).ne hs.symm

end SeedCore.V5.B5Bend.Trap
