import SeedCore.V5.Monopole.B3FluxFamily
import SeedCore.V5.Monopole.B3FluxCurrent

/-!
# Który składnik energii zawodzi w kontrprzykładzie?

Krzywizna jest kwadratowo całkowalna dla wszystkich c. Z kolei dwa styczne
składniki DΦ wnoszą do energii warstwy co najmniej ((1−c+cW)H)², z granicą
(1−c)². Dowód jest niezależny od twierdzenia łączącego strumień ze stopniem.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail
open SeedCore.L5_UnifiedEYMHPlebanski SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Suma kwadratów pola magnetycznego bez stałej normalizacyjnej. -/
def magneticSquare (p : SpatialFields) (x : Space) : ℝ :=
  ∑ i : Fin 3, ‖spatialMagnetic p i x‖ ^ 2

private theorem commutator_square_bound (x : Space) :
    ∑ i : Fin 3, ‖commutatorPart i x‖ ^ 2 ≤ volumeDensity ‖x‖ := by
  let g := gaugeCoeff (‖x‖ ^ 2)
  have he (i : Fin 3) : commutatorPart i x = radialTensor 0 (g ^ 2) i x := by
    rw [commutatorPart, connectionVector, connectionVector, crossAxis_apply, crossAxis_apply,
      adjCross_smul_left, adjCross_smul_right, double_cross_axis]
    simp [radialTensor, g, smul_smul, pow_two, mul_assoc]
  simp only [he]
  rw [radialTensor_norm_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, zero_add]
  have hg : 0 < g := (coeff_bounds (sq_nonneg ‖x‖)).2.1
  have hw := (regularW_bounds ‖x‖).1
  have hi : g ^ 2 * ‖x‖ ^ 2 ≤ higgsSlope ‖x‖ := by
    calc
      _ = g * (1 - regularW ‖x‖) := by
        rw [regularW_factor]
        unfold g
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : 1 - regularW ‖x‖ ≤ 1 + regularW ‖x‖) hg.le
  exact (pow_le_pow_left₀ (by positivity) hi 2).trans (le_add_of_nonneg_right (by positivity))

theorem family_magnetic_bound (c : ℝ) (x : Space) :
    magneticSquare (family c) x ≤
      (2 * (c ^ 2 + (c * (1 - c)) ^ 2)) * volumeDensity ‖x‖ := by
  have hb (i : Fin 3) : spatialMagnetic monopole i x = covariantVector i x :=
    bogomolny_vector i x
  have hu (a b : Space) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [← parallelogram_law_with_norm ℝ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin 3, 2 * (c ^ 2 * ‖covariantVector i x‖ ^ 2 +
        (c * (1 - c)) ^ 2 * ‖commutatorPart i x‖ ^ 2) := by
      unfold magneticSquare
      apply Finset.sum_le_sum
      intro i _
      rw [family_magnetic, hb]
      apply (hu _ _).trans_eq
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        covariantVector_norm_sq]
      linarith [mul_le_mul_of_nonneg_left (commutator_square_bound x) (sq_nonneg (c * (1 - c)))]

/-- Sama całkowalność energii magnetycznej nie zapewnia kwantowania. -/
theorem family_magnetic_finite (c : ℝ) : Integrable (magneticSquare (family c)) := by
  have hc : Continuous (magneticSquare (family c)) := by
    have hh (i : Fin 3) := (spatialMagnetic_contDiff (family_regular c) i).continuous
    unfold magneticSquare
    fun_prop
  have hi : Integrable (fun x : Space => volumeDensity ‖x‖) := by
    have he : (fun x : Space => volumeDensity ‖x‖) = fun x => (4 * π) * density3D x := by
      funext x
      rw [density3D, mul_div_cancel₀ _ (by positivity : 4 * π ≠ 0)]
    rw [he]
    exact density3D_finite_by_tail.const_mul _
  refine (hi.const_mul (2 * (c ^ 2 + (c * (1 - c)) ^ 2))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  have hn : 0 ≤ magneticSquare (family c) x := by unfold magneticSquare; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact family_magnetic_bound c x

/-- Tangencjalna wartość własna DΦ na sferze. -/
def tangentialCoeff (c r : ℝ) := (1 - c + c * regularW r) * higgsCoeff (r ^ 2)

private def radialCoeff (c r : ℝ) :=
  (1 - c) * (2 * deriv higgsCoeff (r ^ 2)) + c * longitudinal r

private theorem family_gradient_tensor (c : ℝ) (x : Space) (i : Fin 3) :
    spatialGradient (family c) i x =
      radialTensor (tangentialCoeff c ‖x‖) (radialCoeff c ‖x‖) i x := by
  have he : spatialGradient (family c) i x =
      (1 - c) • axisDeriv i higgsVector x + c • covariantVector i x := by
    simp only [spatialGradient, covariantVector, family, adjCross_smul_left, sub_smul,
      one_smul, smul_sub]
    abel
  rw [he, higgsVector_deriv, covariantVector_tensor]
  ext j
  simp [radialTensor, tangentialCoeff, radialCoeff, transverse]
  ring

/-- Biegunowa i styczna część pełnej normy DΦ. -/
theorem family_gradient_square (c : ℝ) (x : Space) :
    ∑ i : Fin 3, ‖spatialGradient (family c) i x‖ ^ 2 =
      2 * (tangentialCoeff c ‖x‖) ^ 2 + higgsSlope ‖x‖ ^ 2 := by
  have he : tangentialCoeff c ‖x‖ + radialCoeff c ‖x‖ * ‖x‖ ^ 2 = higgsSlope ‖x‖ := by
    have hs : higgsCoeff (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * deriv higgsCoeff (‖x‖ ^ 2) = higgsSlope ‖x‖ :=
      higgsCoeff_ode (norm_nonneg x)
    have ht := longitudinal_radial (norm_nonneg x)
    unfold transverse at ht
    unfold tangentialCoeff radialCoeff
    linear_combination (1 - c) * hs + c * ht
  simp only [family_gradient_tensor, radialTensor_norm_sq, he]

theorem family_shell_lower (c : ℝ) {R : ℝ} (hR : 0 < R) :
    ((1 - c + c * bpsW R) * bpsH R) ^ 2 ≤ sphericalLayer (spatialMass (family c)) R := by
  let a := tangentialCoeff c R
  have hb (n : UnitSphere) :
      a ^ 2 / (4 * π) ≤ spatialMass (family c) (R • (n : Space)) := by
    rw [spatialMass, Finset.sum_add_distrib, family_gradient_square, norm_radial_unit hR.le]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn : 0 ≤ ∑ i : Fin 3, ‖spatialMagnetic (family c) i (R • (n : Space))‖ ^ 2 := by
      positivity
    unfold a
    linarith [sq_nonneg (higgsSlope R)]
  have hc : Integrable (fun n : UnitSphere => spatialMass (family c) (R • (n : Space))) solidAngle := by
    have hh := spatialMass_continuous (family_regular c)
    exact integrable_angle (by fun_prop)
  have hm := integral_mono (integrable_const _) hc hb
  rw [integral_const, smul_eq_mul, sphere_measure, mul_div_cancel₀ _ (by positivity : 4 * π ≠ 0)] at hm
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (sq_nonneg R))
  unfold a tangentialCoeff
  rw [regularW_eq hR.ne', bpsH_factor]
  exact le_of_eq (by ring)

/-- Rozbieżność wyprowadzona z warstw energii bez argumentu przez strumień. -/
theorem family_infinite_of_ne_one {c : ℝ} (hc : c ≠ 1) :
    ¬ Integrable (spatialMass (family c)) := by
  intro hi
  have ht := ((((bpsW_atTop.const_mul c).const_add (1 - c)).mul bpsH_atTop).pow 2)
  rw [mul_zero, add_zero, mul_one] at ht
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hc))
  have hs := small_layers (spatialMass_continuous (family_regular c)) hi
    (fun x => by unfold spatialMass; positivity) (half_pos hp)
  obtain ⟨R, hR, h₁, h₂⟩ :=
    (hs.and_eventually ((eventually_gt_atTop (0 : ℝ)).and
      (ht.eventually (lt_mem_nhds (half_lt_self hp))))).exists
  exact (not_lt_of_ge (family_shell_lower c h₁)) (hR.trans h₂)

end SeedCore.V5.B3Flux
