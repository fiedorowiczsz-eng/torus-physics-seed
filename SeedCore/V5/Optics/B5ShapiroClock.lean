import SeedCore.V5.Optics.B5ShapiroDelay

/-!
Stałe `k` i stałe `ω` prowadzą do odmiennych pochodnych również dla
zegara kroku. Błąd czynnika Shapiro przy braku kalibracji ma dokładną
postać kwadratową w kroku czasu z ograniczonym współczynnikiem.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology

def yeeHomSlow (dt k ν : ℝ) : ℝ := (deriv (yeeOmega dt ν) k)⁻¹

theorem yeeHomSlow_eq {dt k ν : ℝ} (ht : dt ≠ 0) (h : |dt * omega ν k / 2| < 1) :
    yeeHomSlow dt k ν = ν / cos (k / 2) * clockCos dt (omega ν k) := by
  rw [yeeHomSlow, (yeeOmega_derivative ht h).deriv, inv_div, div_div_eq_mul_div]
  ring

theorem yee_hom_index_derivative {dt k : ℝ} (ht : dt ≠ 0)
    (hc : 0 < cos (k / 2)) (h : |dt * omega 1 k / 2| < 1) :
    HasDerivAt (yeeHomSlow dt k) ((cos (k / 2) * clockCos dt (omega 1 k))⁻¹) 1 := by
  let z := fun ν => dt * omega ν k / 2
  have hz : HasDerivAt z (-(z 1)) 1 := by
    have hu := (hasDerivAt_const (1 : ℝ) (2 * sin (k / 2))).div
      (hasDerivAt_id' 1) (by norm_num)
    refine ((hu.const_mul dt).div_const 2).congr_deriv ?_
    dsimp only [z, omega]
    ring
  have hc' : 0 < clockCos dt (omega 1 k) := clockCos_pos h
  have hr : 0 < 1 - z 1 ^ 2 := Real.sqrt_pos.mp (by
    rw [← clockCos_eq dt (omega 1 k)]
    exact hc')
  have hs : HasDerivAt (fun ν => clockCos dt (omega ν k))
      ((z 1) ^ 2 / clockCos dt (omega 1 k)) 1 := by
    simp_rw [clockCos_eq]
    refine (((hz.pow 2).const_sub 1).sqrt hr.ne').congr_deriv ?_
    simp only [Pi.pow_apply, z]
    ring
  have hd := ((hasDerivAt_id' (1 : ℝ)).div_const (cos (k / 2))).mul hs
  have hsq : clockCos dt (omega 1 k) ^ 2 = 1 - z 1 ^ 2 := by
    rw [clockCos_eq]
    exact Real.sq_sqrt hr.le
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
    linarith
  · filter_upwards [hz.continuousAt.abs.eventually_lt continuousAt_const h] with ν hn
    exact yeeHomSlow_eq ht hn

theorem clockCos_loss {dt w : ℝ} (h : |dt * w / 2| < 1) :
    1 - clockCos dt w = (dt * w / 2) ^ 2 / (1 + clockCos dt w) := by
  have hc := clockCos_pos h
  have hsq : clockCos dt w ^ 2 = 1 - (dt * w / 2) ^ 2 := by
    rw [clockCos_eq]
    exact Real.sq_sqrt (Real.sqrt_pos.mp ((clockCos_eq dt w) ▸ hc)).le
  rw [eq_div_iff (by positivity)]
  nlinarith

theorem shapiro_error_exact {dt k : ℝ} (ht : dt ≠ 0)
    (hc : 0 < cos (k / 2)) (h : |dt * omega 1 k / 2| < 1) :
    deriv (groupSlow k) 1 - deriv (yeeGroupSlow dt k) 1 =
      dt ^ 2 * sin (k / 2) ^ 2 / ((1 + clockCos dt (omega 1 k)) * cos (k / 2) ^ 3) := by
  rw [(shapiro_group_index_derivative hc).deriv, (yee_shapiro_group_index_derivative ht hc h).deriv,
    ← one_sub_mul, clockCos_loss h, omega]
  rw [div_eq_mul_inv _ ((1 + _) * _), mul_inv]
  ring

theorem shapiro_error_bounds {dt k : ℝ} (ht : dt ≠ 0)
    (hc : 0 < cos (k / 2)) (h : |dt * omega 1 k / 2| < 1) :
    0 ≤ deriv (groupSlow k) 1 - deriv (yeeGroupSlow dt k) 1 ∧
    deriv (groupSlow k) 1 - deriv (yeeGroupSlow dt k) 1 ≤
      dt ^ 2 * sin (k / 2) ^ 2 / cos (k / 2) ^ 3 := by
  rw [shapiro_error_exact ht hc h]
  have hp := clockCos_pos h
  constructor
  · positivity
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith))

/-- Granica bez dodatkowego założenia o siatce czasowej. -/
theorem yee_group_index_limit {k : ℝ} (hc : 0 < cos (k / 2)) :
    Tendsto (fun dt => deriv (yeeGroupSlow dt k) 1) (𝓝[≠] (0 : ℝ))
      (𝓝 ((cos (k / 2) ^ 3)⁻¹)) := by
  have hcont : ContinuousAt (fun dt => clockCos dt (omega 1 k) * (cos (k / 2) ^ 3)⁻¹) 0 := by
    simp_rw [clockCos_eq]
    fun_prop
  have hl := hcont.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
  have heq : clockCos 0 (omega 1 k) = 1 := by simp [clockCos_eq]
  unfold ContinuousWithinAt at hl
  dsimp only at hl
  rw [heq, one_mul] at hl
  refine hl.congr' ?_
  have hb : ∀ᶠ dt in 𝓝 (0 : ℝ), |dt * omega 1 k / 2| < 1 :=
    (show ContinuousAt (fun dt => |dt * omega 1 k / 2|) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with dt hn hh
  exact (yee_shapiro_group_index_derivative hn hc hh).deriv.symm

end SeedCore.V5.B5Shapiro
