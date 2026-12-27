import SeedCore.V5.Optics.B5RayMinimum
import SeedCore.V5.Optics.B5RayReparam
import SeedCore.V5.Optics.B5RayContinuation
import SeedCore.V5.Optics.B5RayPunctured
import SeedCore.V5.Optics.B5RayPlanarity
import SeedCore.V5.Optics.B5RayRegular
import SeedCore.V5.Optics.B5RayInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Independent checks on minimization, a nonzero first variation, nonuniform
parameter speed, an exactly curved solution, collision, and nonvacuous
exterior data for the SEED index.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval

open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_CFLInstabilityAndNonlinearFermat

namespace Checks

def east : Plane := !₂[1, 0]
def north : Plane := !₂[0, 1]

theorem east_norm : ‖east‖ = 1 := by
  rw [plane_norm]
  change Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = 1
  norm_num

theorem east_north : ⟪east, north⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  change (0 : ℝ) * star (1 : ℝ) + 1 * star (0 : ℝ) = 0
  simp

def line (t : ℝ) : Plane := t • east

theorem line_derivative (t : ℝ) : HasDerivAt line east t := by
  exact ((hasDerivAt_id t).smul_const east).congr_deriv (one_smul ℝ east)

theorem line_smooth : ContDiff ℝ 1 line := contDiff_id.smul_const east

theorem line_speed (t : ℝ) : ‖deriv line t‖ = 1 := by
  rw [(line_derivative t).deriv, east_norm]

/-- A direct lower bound from the endpoints proves minimality independently
of the Euler-Lagrange equation. -/
theorem straight_minimum : LocalTimeMinimum (fun _ => 1) line 0 1 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro β hβ ha hb _
  have hc : ContinuousOn (deriv β) (Icc 0 1) :=
    fun t ht => (hβ.velocity t ht).continuousWithinAt
  have he : (∫ t in (0 : ℝ)..1, deriv β t) = β 1 - β 0 :=
    integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht => (hβ.diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hβ.diff t (Ioo_subset_Icc_self ht)).hasDerivAt)
      (hc.intervalIntegrable_of_Icc zero_le_one)
  have hl := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := deriv β) (show (0 : ℝ) ≤ 1 from zero_le_one)
  rw [he, ha, hb] at hl
  simp only [line, one_smul, zero_smul, sub_zero, east_norm] at hl
  simpa only [opticalTime, one_mul, line_speed, intervalIntegral.integral_const, sub_zero,
    one_smul] using hl

theorem straight_stationary : Stationary (fun _ => 1) line 0 1 :=
  stationary_of_localTimeMinimum
    (regular_of_unit_speed (fun _ => contDiffAt_const) (fun _ => zero_lt_one)
      line_smooth line_speed zero_lt_one) straight_minimum

/-- Linear transverse index near the x-axis. -/
def tilted (p : Plane) : ℝ := 2 + p 1

def bump (t : ℝ) : Plane := (t * (1 - t)) • north

theorem bump_test : IsTest 0 1 bump := by
  refine ⟨?_, by simp [bump], by simp [bump]⟩
  exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).smul_const north

theorem bump_derivative (t : ℝ) : deriv bump t = (1 - 2 * t) • north := by
  have hd : HasDerivAt (fun u : ℝ => u * (1 - u)) (1 - 2 * t) t := by
    refine ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
    simp only [id_eq]
    ring
  exact (hd.smul_const north).deriv

theorem tilted_regular : RegularSegment tilted line 0 1 := by
  refine regular_of_unit_speed ?_ ?_ line_smooth line_speed zero_lt_one
  · intro t
    exact contDiffAt_const.add
      (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff.contDiffAt
  · intro t
    change 0 < (2 : ℝ) + t * 0
    simp

theorem tilted_pairing (t : ℝ) :
    ⟪force tilted (line t) (deriv line t), bump t⟫ +
      ⟪momentum tilted (line t) (deriv line t), deriv bump t⟫ = t * (1 - t) := by
  have hd : HasFDerivAt tilted (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1) (line t) :=
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).hasFDerivAt.const_add 2
  rw [force, momentum, line_speed, one_smul, inner_gradient_left, hd.fderiv, bump_derivative,
    real_inner_smul_left, real_inner_smul_right, (line_derivative t).deriv, east_north,
    mul_zero, mul_zero, add_zero, bump, map_smul]
  change t * (1 - t) * (1 : ℝ) = _
  rw [mul_one]

/-- The nonzero derivative is computed for the integral of the perturbed
curve, including the perturbed speed, with a test which fixes both ends. -/
theorem tilted_first_variation :
    HasDerivAt (fun e => opticalTime tilted (vary line bump e) 0 1) (1 / 6) 0 := by
  refine (firstVariation tilted_regular bump_test.1).congr_deriv ?_
  simp only [tilted_pairing]
  let G : ℝ → ℝ := fun t => t ^ 2 / 2 - t ^ 3 / 3
  have hd (t : ℝ) : HasDerivAt G (t * (1 - t)) t := by
    refine (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3)
      ).congr_deriv ?_
    norm_num
    ring
  rw [integral_eq_sub_of_hasDerivAt (f := G) (f' := fun t => t * (1 - t))
    (fun t _ => hd t) ((continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
  norm_num [G]

theorem tilted_not_stationary : ¬ Stationary tilted line 0 1 := by
  intro h
  have hbad := tilted_first_variation.unique (h bump bump_test)
  norm_num at hbad

/-- A straight line traversed at genuinely variable positive speed. -/
def nonuniform (t : ℝ) : ℝ := t + t ^ 2

theorem nonuniform_deriv (t : ℝ) : HasDerivAt nonuniform (1 + 2 * t) t := by
  refine ((hasDerivAt_id t).add (hasDerivAt_pow 2 t)).congr_deriv ?_
  norm_num

theorem nonuniform_stationary : RegularSegment (fun _ => 1) nonuniform 0 1 ∧
    Stationary (fun _ => 1) nonuniform 0 1 := by
  have hd : deriv nonuniform = fun t => 1 + 2 * t := funext fun t => (nonuniform_deriv t).deriv
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < deriv nonuniform t := by
    rw [hd]; linarith [ht.1]
  have hr : RegularSegment (fun _ => 1) nonuniform 0 1 :=
    ⟨zero_lt_one, fun t _ => (nonuniform_deriv t).differentiableAt,
      fun t _ => by rw [hd]; fun_prop, fun t ht => (hp t ht).ne',
      fun _ _ => contDiffAt_const, fun _ _ => zero_lt_one⟩
  refine ⟨hr, (stationary_iff_eulerLagrange hr).mpr ?_⟩
  intro t ht
  simp only [gradient_fun_const, smul_zero]
  refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  rw [Real.norm_of_nonneg (hp u hu).le, smul_eq_mul, div_mul_cancel₀ _ (hp u hu).ne']

theorem nonuniform_length_two :
    ∃ σ : ℝ ≃o ℝ, σ 0 = 0 ∧ σ 1 = 2 ∧
      (∀ s ∈ Icc (σ 0) (σ 1), ‖deriv (nonuniform ∘ σ.symm) s‖ = 1) ∧
      opticalTime (fun _ => 1) (nonuniform ∘ σ.symm) (σ 0) (σ 1) =
        opticalTime (fun _ => 1) nonuniform 0 1 := by
  obtain ⟨σ, _, ha, hb, he, hu, _⟩ := fermat_reparametrize
    nonuniform_stationary.1 nonuniform_stationary.2
  refine ⟨σ, ha, ?_, hu, he⟩
  have hi : (∫ t in (0 : ℝ)..1, ‖deriv nonuniform t‖) = nonuniform 1 - nonuniform 0 := by
    refine integral_eq_sub_of_hasDerivAt (f := nonuniform) ?_ ?_
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      rw [(nonuniform_deriv t).deriv, Real.norm_of_nonneg (by linarith [ht.1])]
      exact nonuniform_deriv t
    · exact nonuniform_stationary.1.continuous_speed.intervalIntegrable_of_Icc zero_le_one
  rw [hb, hi]
  norm_num [nonuniform]

/-- A circular orbit in the smooth index 2 / (1 + r²). -/
def lens (r : ℝ) : ℝ := 2 / (1 + r ^ 2)
def orbit (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]
def tangent (t : ℝ) : Plane := !₂[-Real.sin t, Real.cos t]

theorem orbit_deriv (t : ℝ) : HasDerivAt orbit (tangent t) t :=
  plane_derivative.mpr ⟨Real.hasDerivAt_cos t, Real.hasDerivAt_sin t⟩

theorem tangent_deriv (t : ℝ) : HasDerivAt tangent (-orbit t) t :=
  plane_derivative.mpr ⟨(Real.hasDerivAt_sin t).neg, Real.hasDerivAt_cos t⟩

theorem orbit_norm (t : ℝ) : ‖orbit t‖ = 1 := by
  rw [plane_norm]
  change Real.sqrt (Real.cos t ^ 2 + Real.sin t ^ 2) = 1
  rw [add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

theorem tangent_norm (t : ℝ) : ‖tangent t‖ = 1 := by
  rw [plane_norm]
  change Real.sqrt ((-Real.sin t) ^ 2 + Real.cos t ^ 2) = 1
  rw [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]

theorem lens_deriv : HasDerivAt lens (-1) 1 := by
  refine ((hasDerivAt_const (1 : ℝ) (2 : ℝ)).div
    ((hasDerivAt_pow 2 1).const_add 1) (by norm_num)).congr_deriv ?_
  norm_num

theorem lens_smooth : ContDiff ℝ 2 (radial lens : Plane → ℝ) :=
  contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) (fun _ => by positivity)

theorem orbit_ray : IsRayOn (radial lens) orbit tangent univ := by
  intro t _
  refine ⟨orbit_deriv t, ?_⟩
  have hn : orbit t ≠ 0 := norm_ne_zero_iff.mp (by rw [orbit_norm]; exact one_ne_zero)
  have hd : HasDerivAt lens (-1) ‖orbit t‖ := by rw [orbit_norm]; exact lens_deriv
  have he : (fun u => radial lens (orbit u) • tangent u) = tangent := by
    funext u
    rw [radial, orbit_norm, show lens 1 = 1 by norm_num [lens], one_smul]
  rw [he, gradient_radial_of_hasDerivAt hn hd, orbit_norm, div_one, neg_one_smul]
  exact tangent_deriv t

theorem orbit_fermat : FermatArc (radial lens) orbit ∧
    IsFermatSphericalRay lens (deriv lens) (coord 0 orbit) (coord 1 orbit)
      (coord 0 tangent) (coord 1 tangent) := by
  have hp (p : Plane) : 0 < radial lens p := by unfold radial lens; positivity
  have hd : deriv orbit = tangent := funext fun t => (orbit_deriv t).deriv
  have h : SecondOrderIVP (radial lens) 0 (orbit 0) (tangent 0) univ orbit := by
    rw [secondOrder_iff_ray (fun _ _ => lens_smooth.differentiable two_ne_zero _)
      (fun _ _ => hp _), hd]
    exact ⟨rfl, rfl, orbit_ray⟩
  refine ⟨h.fermatArc (fun _ => lens_smooth.contDiffAt) (fun _ => hp _) (tangent_norm _),
    (seed_iff_ray_of_smooth lens_smooth hp).mpr ⟨?_, orbit_ray⟩⟩
  intro t
  exact norm_ne_zero_iff.mp (by rw [orbit_norm]; exact one_ne_zero)

/-- The collision counterexample has unit initial speed in a real plane. -/
theorem inverse_index_collision :
    ¬ ∃ x v : ℝ → Plane, x 0 = east ∧ v 0 = -east ∧
      IsRayOn (radial (fun r => r⁻¹)) x v univ :=
  inverse_radius_no_global east_norm (fun _ _ => rfl)

def diagonal : Plane := !₂[1, 1]

/-- At nonzero angular momentum the inverse-radius profile can still have
no global ray. The prescribed velocity also has a radial component. -/
theorem inverse_index_oblique :
    ¬ ∃ x v : ℝ → Plane, x 0 = diagonal ∧ v 0 = east ∧
      IsRayOn (radial (fun r => r⁻¹)) x v univ := by
  refine inverse_radius_oblique_no_global (A := EuclideanSpace.proj 0)
    (B := EuclideanSpace.proj 1) east_norm (fun _ _ => rfl) ?_ ?_ 0
  · have hq : diagonal ≠ 0 := by
      intro he
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg (fun p : Plane => p 0) he)
    change ‖diagonal‖⁻¹ * ((1 : ℝ) * 0 - 1 * 1) ≠ 0
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hq)) (by norm_num)
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change (1 : ℝ) * star (1 : ℝ) + 0 * star (1 : ℝ) ≠ 0
    simp

/-- Even a smooth constant index cannot make the strictly positive-radius
SEED predicate hold along a ray passing through the origin. -/
theorem seed_center_excluded :
    ¬ ∃ x v : ℝ → Plane, x 0 = east ∧ v 0 = -east ∧
      IsFermatSphericalRay (fun _ => 1) (fun _ => 0)
        (coord 0 x) (coord 1 x) (coord 0 v) (coord 1 v) := by
  rintro ⟨x, v, hx, hv, h⟩
  obtain ⟨hne, hr⟩ := (seed_iff_ray (fun _ _ => hasDerivAt_const _ _) ).mp h
  have hz := (incoming_collision east_norm (fun _ _ => contDiffAt_const)
    (fun _ _ => zero_lt_one) hr hx hv).1
  exact (hne 1).1 hz

def upper : Plane := !₂[0, 8]

theorem upper_norm : ‖upper‖ = 8 := by
  rw [plane_norm]
  change Real.sqrt ((0 : ℝ) ^ 2 + 8 ^ 2) = 8
  rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]

theorem upper_angular_sq :
    (angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
      (radial (opticalProfile 1 1)) upper east) ^ 2 = 320 / 3 := by
  rw [angular, radial, upper_norm, opticalProfile_eq]
  change (Real.sqrt ((1 + 2 * 1 * 1 / 8) / (1 - 2 * 1 / 8)) *
    (0 * 0 - 8 * 1)) ^ 2 = (320 : ℝ) / 3
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- A concrete positive-mass SEED Cauchy problem, with no supplied ray. -/
theorem upper_seed_unique :
    ∃! X : ℝ → Plane, X 0 = upper ∧ deriv X 0 = east ∧
      IsFermatSphericalRay (opticalProfile 1 1) (opticalIndexRadialDeriv 1 1)
        (coord 0 X) (coord 1 X) (coord 0 (deriv X)) (coord 1 (deriv X)) := by
  refine existsUnique_optical_seed (γ := 1) (M := 1) (q := upper) (by norm_num) zero_lt_one ?_
    east_norm ?_ 0
  · rw [upper_norm]; norm_num
  · rw [upper_angular_sq]; norm_num

/-- Even a strictly positive polynomial profile on all of ℝ may fail to
give a differentiable spatial medium at the centre. -/
theorem smooth_profile_cusp :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ r, 0 < ρ r) ∧
      ¬ DifferentiableAt ℝ (radial ρ) (0 : Plane) := by
  refine ⟨fun r => 1 + nonuniform r, ?_, ?_, ?_⟩
  · unfold nonuniform
    fun_prop
  · intro r
    unfold nonuniform
    nlinarith [sq_nonneg (r + 1 / 2)]
  · exact no_spatial_derivative_of_slope east_norm ((nonuniform_deriv 0).const_add 1)
      (by norm_num)

/-- A spatial ray for a nonconstant unbounded index. Position and velocity
stay in the initial span, without choosing plane coordinates in advance. -/
theorem planar_in_three_dimensions (q w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 3), X 0 = q ∧ deriv X 0 = w ∧
      FermatArc (radial (fun r => 1 + r ^ 2)) X ∧
      ∀ t, X t ∈ Submodule.span ℝ ({q, w} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        deriv X t ∈ Submodule.span ℝ ({q, w} : Set (EuclideanSpace ℝ (Fin 3))) := by
  let ρ : ℝ → ℝ := fun r => 1 + r ^ 2
  have hn : ContDiff ℝ 2 (radial ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    radial_sq_contDiff (g := fun r => 1 + r) (fun _ _ => rfl)
      (fun _ _ => contDiffAt_const.add contDiffAt_id)
  have hp (p : EuclideanSpace ℝ (Fin 3)) : 0 < radial ρ p := by
    change 0 < 1 + ‖p‖ ^ 2
    positivity
  obtain ⟨X, ⟨hx, hv, hf⟩, _⟩ := existsUnique_global_fermat hn hp q hw 0
  have hr := hf.isRayOn (fun _ => hn.contDiffAt.of_le one_le_two) (fun _ => hp _)
  refine ⟨X, hx, hv, hf, fun t => ?_⟩
  simpa only [hx, hv] using hr.planar isOpen_univ isPreconnected_univ
    (fun _ _ => hn.contDiffAt) (fun _ _ => hp _) (mem_univ 0) t (mem_univ t)

/-- The cubic term in the radius gives a regular but nonquadratic
spatial medium. The actual line through the centre is stationary on every
segment, with regularity supplied by the centre criterion. -/
theorem cubic_through_center : FermatArc (radial (fun r => 1 + r ^ 3)) line := by
  let ρ : ℝ → ℝ := fun r => 1 + r ^ 3
  have hc (r : ℝ) (_ : 0 ≤ r) : ContDiffAt ℝ 2 ρ r := by
    unfold ρ
    fun_prop
  have hp (r : ℝ) (hr : 0 ≤ r) : 0 < ρ r := by unfold ρ; positivity
  have hd : deriv ρ 0 = 0 := by
    have h : HasDerivAt ρ 0 0 := by
      refine ((hasDerivAt_pow 3 (0 : ℝ)).const_add 1).congr_deriv ?_
      norm_num
    exact h.deriv
  have hn : ContDiff ℝ 2 (radial ρ : Plane → ℝ) := radial_contDiff_two hc hd
  obtain ⟨X, ⟨hx, hv, hf⟩, _⟩ := existsUnique_global_profile hc hp hd 0 east_norm 0
  have hp' (t : ℝ) : 0 < radial ρ (X t) := hp _ (norm_nonneg _)
  have hr := hf.isRayOn (fun _ => hn.contDiffAt.of_le one_le_two) hp'
  have hz : bouguerSq ρ (X 0) (deriv X 0) = 0 := by simp [hx, bouguerSq]
  have hl := (hr.central_line (fun _ => hn.differentiable two_ne_zero _) hp' (hf.2.1 0) hz).2
  have he : X = line := by
    funext t
    simp only [hl t, hx, hv, sub_zero, zero_add, line]
  rwa [he] at hf

/-- A singular profile for which nonradial initial data still generate a
unique complete SEED trajectory. Its optical radius tends to zero. -/
theorem inverse_sqrt_complete :
    ∃! X : ℝ → Plane, X 0 = north ∧ deriv X 0 = east ∧
      IsFermatSphericalRay (fun r => (Real.sqrt r)⁻¹) (deriv (fun r => (Real.sqrt r)⁻¹))
        (coord 0 X) (coord 1 X) (coord 0 (deriv X)) (coord 1 (deriv X)) := by
  let ρ : ℝ → ℝ := fun r => (Real.sqrt r)⁻¹
  have hn (r : ℝ) (hr : 0 < r) : ContDiffAt ℝ 2 ρ r :=
    (contDiffAt_id.sqrt hr.ne').inv (Real.sqrt_pos.mpr hr).ne'
  have hp (r : ℝ) (hr : 0 < r) : 0 < ρ r := inv_pos.mpr (Real.sqrt_pos.mpr hr)
  have hlim : Tendsto (fun r => ρ r * r) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.continuousWithinAt
        (x := (0 : ℝ)) (s := Ioi 0)).tendsto
    refine h₀.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    change Real.sqrt r = (Real.sqrt r)⁻¹ * r
    calc
      Real.sqrt r = (Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) :=
        (inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hr').ne' _).symm
      _ = (Real.sqrt r)⁻¹ * r := by rw [Real.mul_self_sqrt hr'.le]
  refine (existsUnique_punctured_seed_iff (q := north) hn hp hlim east_norm 0).mpr ?_
  change ρ ‖north‖ * ((0 : ℝ) * 0 - 1 * 1) ≠ 0
  have he : north ≠ 0 := by
    intro h
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg (fun p : Plane => p 1) h)
  exact mul_ne_zero (hp _ (norm_pos_iff.mpr he)).ne' (by norm_num)

end Checks

end SeedCore.V5.B5Ray
