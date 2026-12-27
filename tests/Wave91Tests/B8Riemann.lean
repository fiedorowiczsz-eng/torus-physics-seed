import SeedCore.V5.Green.B8RiemannContinuum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Independent checks of signs, normalizations, parity and large distance
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real ENNReal
open SeedCore.L5_CoulombAndGreen
open scoped ComplexConjugate

theorem test_odd_node : node (fun _ => 0 : Grid 3) = fun _ => -(1 : ℝ) / 3 := by
  funext i
  norm_num [node]

theorem test_even_nyquist : symbol (node (fun _ => 0 : Grid 4)) = 12 := by
  have he : node (fun _ => 0 : Grid 4) = fun _ => -(1 : ℝ) / 2 := by
    funext i
    norm_num [node]
  rw [he, symbol]
  have hs : Real.sin (π * (-1 / 2)) ^ 2 = 1 := by
    rw [show π * (-1 / 2) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  simp only [hs]
  norm_num

theorem test_one_site (x : Site) : fourierSum 1 x = 0 := by
  rw [fourierSum_eq_centered]
  have hz (k : Grid 1) : node k = 0 := (node_eq_zero_iff k).mpr (Subsingleton.elim _ _)
  simp [centeredSum, hz, mode_zero]

/-- Independent enumeration of the eight residue vectors of the smallest nontrivial cube. -/
def binaryCube : Grid 2 ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun k := (k 0, k 1, k 2)
  invFun v := ![v.1, v.2.1, v.2.2]
  left_inv k := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem test_two_site_origin : lapGreen (n := cube 2) (charge 2) 0 = 29 / 192 := by
  have hh (k : Fin 2) : 4 * Real.sin (π * (k.val / (2 : ℝ))) ^ 2 = 4 * k.val := by
    fin_cases k <;> norm_num [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
  have he (k : Grid 2) : eigenvalue k =
      4 * (k 0).val + 4 * (k 1).val + 4 * (k 2).val := by
    simp only [eigenvalue_eq, Fin.sum_univ_three, Nat.cast_ofNat, hh]
  have h : torusGreen 2 0 = (29 : ℂ) / 192 := by
    rw [torusGreen_all, ← Equiv.sum_comp binaryCube.symm]
    have h0 (v : Fin 2 × Fin 2 × Fin 2) : binaryCube.symm v 0 = v.1 := rfl
    have h1 (v : Fin 2 × Fin 2 × Fin 2) : binaryCube.symm v 1 = v.2.1 := rfl
    have h2 (v : Fin 2 × Fin 2 × Fin 2) : binaryCube.symm v 2 = v.2.2 := rfl
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, he, character_zero, h0, h1, h2]
    norm_num
  simp only [lapGreen_eq_torusGreen, h]
  norm_num

theorem test_reflection (x : Site) : infiniteGreen (-x) = infiniteGreen x := by
  have he (ξ : Freq) : mode (-x) ξ = conj (mode x ξ) := by
    simp only [mode, wave_neg, map_div₀, Complex.conj_ofReal]
  simp_rw [infiniteGreen, he, integral_conj]
  exact Complex.conj_eq_iff_re.mpr (infiniteGreen_real x)

theorem test_nearest_neighbor : infiniteGreen 0 - infiniteGreen (axis 0) = 1 / 6 := by
  have he (i : Fin 3) : infiniteGreen (axis i) = infiniteGreen (axis 0) := by
    rw [infiniteGreen_heat, infiniteGreen_heat]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    let e := Equiv.swap (0 : Fin 3) i
    have hs : e i = 0 := Equiv.swap_apply_right 0 i
    unfold heat
    refine Fintype.prod_equiv e _ _ fun j => ?_
    have hj : e j = 0 ↔ j = i := by
      rw [← hs, e.injective.eq_iff]
    simp only [axis, Pi.single_apply, hj]
  have h := infiniteGreen_poisson 0
  simp only [zero_add, zero_sub, test_reflection, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ite_true] at h
  linear_combination h / 6

theorem test_axis_limit :
    Tendsto (fun n : ℕ => (n : ℂ) * infiniteGreen (fun i => if i = 0 then n else 0))
      atTop (𝓝 (1 / (4 * (π : ℂ)))) := by
  let x (n : ℕ) : Site := fun i => if i = 0 then n else 0
  have hr (n : ℕ) : radius (x n) = n := by
    simp [radius, x, Real.sqrt_sq (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht : Tendsto x atTop (comap radius atTop) := by
    rw [tendsto_comap_iff]
    simpa only [Function.comp_def, hr] using (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, hr, Complex.ofReal_natCast] using infiniteGreen_farField.comp ht

/-- A concrete simultaneous limit, with h = 1/(n+1), box side (n+1)²+1
and the observation at physical position (1,0,0). -/
theorem test_joint_axis :
    Tendsto (fun n : ℕ => (↑(n + 1) : ℂ) * fourierSum ((n + 1) ^ 2 + 1)
      (fun i => if i = 0 then (↑(n + 1) : ℤ) else 0)) atTop (𝓝 (1 / (4 * (π : ℂ)))) := by
  let p : Freq := fun i => if i = 0 then 1 else 0
  let h (n : ℕ) := 1 / (↑(n + 1) : ℝ)
  let N (n : ℕ) := (n + 1) ^ 2
  have hp : p ≠ 0 := by
    intro he
    have hh := congrFun he 0
    simp [p] at hh
  have hr : physicalRadius p = 1 := by simp [physicalRadius, p]
  have hh : Tendsto h atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    · exact mem_Ioi.mpr (by unfold h; positivity)
  have hv : Tendsto (fun n => (↑(N n + 1) : ℝ) * h n) atTop atTop := by
    have ht : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    refine tendsto_atTop_mono (fun n => ?_) ht
    have hn : (0 : ℝ) < ↑(n + 1) := by positivity
    calc
      _ = ((↑(n + 1) : ℝ) ^ 2) * h n := by unfold h; field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by unfold h; positivity)
        unfold N
        exact_mod_cast Nat.le_succ ((n + 1) ^ 2)
  have hx (n : ℕ) : siteAt (h n) p = fun i => if i = 0 then (↑(n + 1) : ℤ) else 0 := by
    funext i
    by_cases hi : i = 0 <;> simp [siteAt, h, p, hi]
  have ht := fourierSum_joint_continuum hp N h hh hv
  rw [hr, Complex.ofReal_one, mul_one] at ht
  refine ht.congr fun n => ?_
  rw [hx]
  unfold h N
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, div_div_eq_mul_div,
    div_one, mul_comm]

theorem test_negative_rounding : siteAt (1 / 3) (fun _ => -1 / 2) = fun _ => -2 := by
  funext i
  apply Int.floor_eq_iff.mpr
  norm_num

theorem test_subcritical (x : Site) :
    Tendsto (fun N => eLpNorm (interpolate N (mode x) - mode x) (4 / 3)
      (volume.restrict zone)) atTop (𝓝 0) := by
  apply interpolate_tendsto_eLpNorm
  · norm_num
  · exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  · norm_num

theorem test_critical (x : Site) (N : ℕ) :
    eLpNorm (interpolate N (mode x) - mode x) (3 / 2) (volume.restrict zone) = ∞ := by
  apply interpolate_error_top
  · norm_num
  · exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  · norm_num

theorem test_unit_period_not_free :
    ¬ Tendsto (fun n : ℕ =>
      lapGreen (n := cube (n + 1)) (charge (n + 1))
        (wrap (n + 1) (siteAt (1 / (↑(n + 1) : ℝ)) (unitPoint 0))) / (1 / (↑(n + 1) : ℝ)))
      atTop (𝓝 (1 / (4 * π))) :=
  not_tendsto_nhds_of_tendsto_atTop (lapGreen_fixed_period_diverges 0) _

/-- The continuum formula cannot hold identically on the punctured lattice.
At twice a coordinate unit, it violates the lattice harmonicity equation. -/
theorem test_coulomb_not_exact :
    ¬ ∀ x : Site, x ≠ 0 → (infiniteGreen x).re = 1 / (4 * π * radius x) := by
  intro hex
  let x : Site := fun i => if i = 0 then 2 else 0
  have hx : x ≠ 0 := by
    intro he
    have hh := congrFun he 0
    norm_num [x] at hh
  have hp (i : Fin 3) : x + axis i ≠ 0 := by
    intro he
    have hh := congrFun he 0
    fin_cases i <;> norm_num [x, axis, Pi.single_apply] at hh
  have hm (i : Fin 3) : x - axis i ≠ 0 := by
    intro he
    have hh := congrFun he 0
    fin_cases i <;> norm_num [x, axis, Pi.single_apply] at hh
  let v (z : Site) := 4 * π * (infiniteGreen z).re
  have hv (z : Site) (hz : z ≠ 0) : v z = 1 / radius z := by
    unfold v
    rw [hex z hz, ← div_div, ← mul_div_assoc, mul_one_div_cancel (by positivity)]
  have he : latticeLap v x = 0 := by
    unfold v
    rw [latticeLap_scale, latticeLap_infinite, ite_eq_right hx, mul_zero]
  have hplus (i : Fin 3) : v (x + axis i) = 1 / radius (x + axis i) := hv _ (hp i)
  have hminus (i : Fin 3) : v (x - axis i) = 1 / radius (x - axis i) := hv _ (hm i)
  simp only [latticeLap, hv x hx, hplus, hminus, Fin.sum_univ_three] at he
  have h4 : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h9 : Real.sqrt 9 = 3 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [radius, Fin.sum_univ_three, x, axis, Pi.single_apply] at he
  rw [h4, h9] at he
  have hs : (5 : ℝ) / 12 < 1 / Real.sqrt 5 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  rw [one_div] at hs
  linarith

end SeedCore.V5.B8Riemann

end
