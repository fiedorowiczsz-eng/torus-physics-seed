import SeedCore.V5.Green.B8DeltaGridEnergy
import SeedCore.V5.Green.B8DeltaOperator

/-!
The actual SEED solve, linearized on arbitrary finite data by removing
their discrete zero mode first. A sum of directional differences
automatically has zero mean.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

variable {k : ℕ}

def gridAverage (z : Cube k → ℝ) := (∑ i, z i) / Fintype.card (Cube k)

def gridNormalized (z : Cube k → ℝ) := fun i ↦ z i - gridAverage z

theorem gridNormalized_zero (z : Cube k → ℝ) : ∑ i, gridNormalized z i = 0 := by
  unfold gridNormalized gridAverage
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_div_cancel₀ _ (by positivity), sub_self]

def gridInverse (k : ℕ) (h : ℝ) : (Cube k → ℝ) →L[ℝ] (Cube k → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ h ^ 2 • ∑ i, chargeGreen (m := k) p i •
    (ContinuousLinearMap.proj i : (Cube k → ℝ) →L[ℝ] ℝ)

theorem gridInverse_sum (k : ℕ) (h : ℝ) (z : Cube k → ℝ) (p : Cube k) :
    gridInverse k h z p = h ^ 2 * ∑ i, chargeGreen (m := k) p i * z i := by
  simp only [gridInverse, ContinuousLinearMap.pi_apply, smul_apply,
    sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

theorem gridInverse_seed (k : ℕ) (h : ℝ) (z : Cube k → ℝ) (p : Cube k) :
    gridInverse k h z p = h ^ 2 * lapGreen (n := side k) (gridNormalized z) p := by
  rw [gridInverse_sum, chargeGreen_representation (gridNormalized_zero z)]
  simp only [gridNormalized, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    chargeGreen_zero_mean, zero_mul, sub_zero]

theorem gridInverse_meshNewton (k : ℕ) (h : ℝ) (f : R3 → ℝ) :
    gridInverse k h (fun i ↦ f (grid h i)) = meshNewton k h f := by
  funext p
  rw [gridInverse_seed]
  rfl

theorem gridInverse_zero_mean (k : ℕ) (h : ℝ) (z : Cube k → ℝ) :
    (∑ i, gridInverse k h z i) = 0 := by
  simp only [gridInverse_seed, ← Finset.mul_sum, sum_lapGreen, mul_zero]

theorem gridInverse_lap (k : ℕ) (h : ℝ) (z : Cube k → ℝ) (p : Cube k) :
    lap (n := side k) (gridInverse k h z) p = h ^ 2 * gridNormalized z p := by
  conv_rhs => rw [← lap_lapGreen (n := side k) (gridNormalized_zero z)]
  rw [lap_centered, lap_centered, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [gridInverse_seed]; ring

theorem axisLap_total_zero (a : Fin 3) (z : Cube k → ℝ) : ∑ i, axisLap (k := k) a z i = 0 := by
  have he := axisLap_parts (k := k) a (fun _ ↦ 1) z
  simpa only [one_mul, electro, sub_self, neg_zero, zero_mul, Finset.sum_const_zero] using he

theorem gridInverse_lap_factor (h c : ℝ) (v : Cube k → ℝ) (w : Fin 3 → Cube k → ℝ)
    (he : ∀ i, h ^ 2 * (v i - c) = ∑ a, axisLap (k := k) a (w a) i) (i : Cube k) :
    lap (n := side k) (gridInverse k h v) i = ∑ a, axisLap (k := k) a (w a) i := by
  have hsum : (∑ i, h ^ 2 * (v i - c)) = 0 := by
    simp_rw [he]
    rw [Finset.sum_comm]
    simp only [axisLap_total_zero, Finset.sum_const_zero]
  have hc : h ^ 2 * gridAverage v = h ^ 2 * c := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_sub] at hsum
    rw [gridAverage, ← mul_div_assoc, div_eq_iff (by positivity)]
    rw [sub_eq_zero.mp hsum]
    ring
  rw [gridInverse_lap, ← he, gridNormalized, mul_sub, mul_sub, hc]

theorem gridInverse_defect (h c : ℝ) (v z : Cube k → ℝ) (w : Fin 3 → Cube k → ℝ)
    (he : ∀ i, h ^ 2 * (v i - c) = ∑ a, axisLap (k := k) a (w a) i) (i : Cube k) :
    lap (n := side k) (gridInverse k h v - z) i =
      ∑ a, axisLap (k := k) a (w a - z) i := by
  have ht := gridInverse_lap_factor h c v w he i
  rw [axisLap_sum] at ht
  rw [axisLap_sum]
  calc
    _ = (∑ a, axisLap (k := k) a (gridInverse k h v) i) - ∑ a, axisLap (k := k) a z i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [axisLap_eq, Pi.sub_apply]; ring
    _ = _ := by
      rw [ht, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [axisLap_eq, Pi.sub_apply]; ring

end SeedCore.V5.B8Delta
