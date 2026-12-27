import SeedCore.V5.YangMills.B1RestrictAngle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Regularny zamiennik energii kąta

Do kąta π/2 zachowujemy kwadrat, dalej używamy stycznej jako funkcji
działania Wilsona. Przedłużenie na ujemne argumenty służy wyłącznie
do dowodu klasy C¹ w całej przestrzeni otaczającej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open scoped Topology


open Real (pi)

def capCore (w : ℝ) : ℝ := w / Real.sinc (Real.arccos (1 - w / 2) / 2) ^ 2

def capTail (w : ℝ) : ℝ := (pi / 2) ^ 2 + pi / 2 * (w - 2)

def capAngle (w : ℝ) : ℝ := if w ≤ 2 then capCore w else capTail w

def capPrime (w : ℝ) : ℝ := (Real.sinc (Real.arccos (max 0 (1 - w / 2))))⁻¹

theorem capCore_eq {w : ℝ} (h₀ : 0 ≤ w) (h₂ : w ≤ 4) : capCore w = squareAngle w :=
  (squareAngle_ratio (show |1 - w / 2| ≤ 1 by rw [abs_le]; constructor <;> linarith)).symm

theorem cap_match : capCore 2 = capTail 2 := by
  rw [capCore_eq (by norm_num) (by norm_num), squareAngle, capTail]
  norm_num

theorem capPrime_tail {w : ℝ} (h : 2 ≤ w) : capPrime w = pi / 2 := by
  have he : 1 - w / 2 ≤ 0 := by linarith
  rw [capPrime, max_eq_left he, Real.arccos_zero, Real.sinc_of_ne_zero
    (by positivity : pi / 2 ≠ 0), Real.sin_pi_div_two, one_div, inv_inv]

theorem capPrime_continuous : Continuous capPrime := by
  have hc : Continuous (fun w : ℝ => Real.sinc (Real.arccos (max 0 (1 - w / 2)))) := by
    fun_prop
  refine hc.inv₀ fun w => (Real.sinc_pos ?_).ne'
  rw [abs_of_nonneg (Real.arccos_nonneg _)]
  exact (Real.arccos_le_pi_div_two.mpr (le_max_left _ _)).trans_lt (by linarith [Real.pi_pos])

theorem capCore_zero : HasDerivAt capCore 1 0 := by
  let g := fun w : ℝ => Real.sinc (Real.arccos (1 - w / 2) / 2) ^ 2
  have hc : Continuous g := by unfold g; fun_prop
  have h₀ : g 0 = 1 := by simp [g]
  have he : slope capCore 0 = fun t => slope (fun x : ℝ => x) 0 t / g t := by
    funext t
    rw [slope_def_field, slope_def_field, capCore, capCore, zero_div, sub_zero, sub_zero,
      div_right_comm]
  rw [hasDerivAt_iff_tendsto_slope, he]
  have hh := (hasDerivAt_id' (0 : ℝ)).tendsto_slope.div
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (show g 0 ≠ 0 by rw [h₀]; norm_num)
  simpa only [h₀, div_one] using! hh

theorem capCore_rate {w : ℝ} (h₂ : w ≤ 2) : HasDerivAt capCore (capPrime w) w := by
  rcases lt_trichotomy w 0 with hn | hz | hp
  · have he (t : ℝ) (ht : t < 0) : capCore t = t := by
      simp [capCore, Real.arccos_of_one_le (by linarith : 1 ≤ 1 - t / 2)]
    have hd : capPrime w = 1 := by
      simp [capPrime, Real.arccos_of_one_le
        (le_trans (by linarith : 1 ≤ 1 - w / 2) (le_max_right 0 _))]
    rw [hd]
    exact (hasDerivAt_id' w).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hn) fun t ht => he t ht)
  · subst w
    have hh : capPrime 0 = 1 := by norm_num [capPrime]
    rw [hh]
    exact capCore_zero
  · have h₀ : 0 ≤ 1 - w / 2 := by linarith
    have h₁ : 1 - w / 2 < 1 := by linarith
    have ha := (Real.hasDerivAt_arccos (show 1 - w / 2 ≠ -1 by linarith) h₁.ne).comp w
      (((hasDerivAt_id' w).div_const 2).const_sub 1)
    have hd : HasDerivAt squareAngle (capPrime w) w := by
      refine (ha.fun_pow 2).congr_deriv ?_
      simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rw [capPrime, max_eq_right h₀, Real.sinc_of_ne_zero (Real.arccos_pos.mpr h₁).ne',
        Real.sin_arccos, inv_div]
      ring
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hp (by linarith : w < 4)) fun _ ht =>
        capCore_eq ht.1.le ht.2.le)

theorem capTail_rate (w : ℝ) : HasDerivAt capTail (pi / 2) w := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' w).sub_const 2).const_mul (pi / 2)).const_add ((pi / 2) ^ 2))

theorem capAngle_rate (w : ℝ) : HasDerivAt capAngle (capPrime w) w := by
  rcases lt_trichotomy w 2 with hl | he | hr
  · exact (capCore_rate hl.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hl) fun _ hx => ite_eq_left (le_of_lt hx))
  · subst w
    have h₁ : HasDerivWithinAt capAngle (capPrime 2) (Set.Iic 2) 2 :=
      (capCore_rate (w := 2) le_rfl).hasDerivWithinAt.congr_of_mem
        (fun _ hx => ite_eq_left hx) Set.self_mem_Iic
    have h₂ : HasDerivWithinAt capAngle (capPrime 2) (Set.Ioi 2) 2 := by
      rw [capPrime_tail le_rfl]
      exact (capTail_rate 2).hasDerivWithinAt.congr (fun _ ht => ite_eq_right (not_le.mpr ht))
        ((show capAngle 2 = capCore 2 from ite_eq_left le_rfl).trans cap_match)
    have hh := h₁.union h₂
    rwa [Set.Iic_union_Ioi,hasDerivWithinAt_univ] at hh
  · rw [capPrime_tail hr.le]
    exact (capTail_rate w).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun _ hx => ite_eq_right (not_le.mpr hx))

theorem capAngle_C1 : ContDiff ℝ 1 capAngle := by
  rw [contDiff_one_iff_deriv, show deriv capAngle = capPrime from
    funext fun x => (capAngle_rate x).deriv]
  exact ⟨fun x => (capAngle_rate x).differentiableAt,capPrime_continuous⟩

end SeedCore.V5.B1Restrict
