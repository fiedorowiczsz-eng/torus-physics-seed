import SeedCore.V5.YangMills.B1RestrictCap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Lipschitzowska pochodna regularnego przedłużenia

Mimo osobliwości odrębnej funkcji arccos w jedynce, współczynnik siły
jako funkcja śladu jest globalnie Lipschitzowski ze stałą π/4.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open scoped Topology


open Real (pi)

def ratioDerivative (θ : ℝ) : ℝ :=
  (Real.sin θ - θ * Real.cos θ) / (2 * Real.sin θ ^ 3)

theorem ratioDerivative_bounds {θ : ℝ} (h₀ : 0 < θ) (h₂ : θ < pi / 2) :
    0 ≤ ratioDerivative θ ∧ ratioDerivative θ ≤ pi / 4 := by
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith)
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith)
  have hsc : θ * Real.cos θ ≤ Real.sin θ := by
    have hh := Real.cos_le_sinc (show |θ| < pi / 2 by rwa [abs_of_pos h₀])
    rw [Real.sinc_of_ne_zero h₀.ne', le_div_iff₀ h₀, mul_comm] at hh
    exact hh
  have hsq : 1 - Real.cos θ ≤ Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  have hθ : θ ≤ pi / 2 * Real.sin θ := by
    have hh := Real.mul_le_sin h₀.le h₂.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hh
    linarith
  unfold ratioDerivative
  refine ⟨div_nonneg (sub_nonneg.mpr hsc) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  calc
    Real.sin θ - θ * Real.cos θ ≤ θ * (1 - Real.cos θ) := by linarith [Real.sin_le h₀.le]
    _ ≤ θ * Real.sin θ ^ 2 := mul_le_mul_of_nonneg_left hsq h₀.le
    _ ≤ (pi / 2 * Real.sin θ) * Real.sin θ ^ 2 :=
      mul_le_mul_of_nonneg_right hθ (sq_nonneg _)
    _ = _ := by ring

theorem capPrime_interior {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 2) :
    capPrime w = Real.arccos (1 - w / 2) / Real.sin (Real.arccos (1 - w / 2)) := by
  rw [capPrime, max_eq_right (by linarith [hw.2] : 0 ≤ 1 - w / 2),
    Real.sinc_of_ne_zero (Real.arccos_pos.mpr (by linarith [hw.1] : 1 - w / 2 < 1)).ne',
    inv_div]

theorem capPrime_rate {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt capPrime (ratioDerivative (Real.arccos (1 - w / 2))) w := by
  let θ := Real.arccos (1 - w / 2)
  have hp : 0 < θ := Real.arccos_pos.mpr (by linarith [hw.1])
  have ht : θ < pi / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith [hw.2])
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have hd : HasDerivAt (fun x : ℝ => Real.arccos (1 - x / 2)) (1 / (2 * Real.sin θ)) w := by
    have hh := (Real.hasDerivAt_arccos (show 1 - w / 2 ≠ -1 by linarith [hw.2])
      (show 1 - w / 2 ≠ 1 by linarith [hw.1])).comp w (((hasDerivAt_id' w).div_const 2).const_sub 1)
    refine hh.congr_deriv ?_
    unfold θ
    rw [Real.sin_arccos]
    ring
  have hh : HasDerivAt (fun x => Real.arccos (1 - x / 2) / Real.sin (Real.arccos (1 - x / 2)))
      (ratioDerivative θ) w := by
    refine (hd.div hd.sin hs.ne').congr_deriv ?_
    change ((1 / (2 * Real.sin θ)) * Real.sin θ - θ * (Real.cos θ * (1 / (2 * Real.sin θ)))) /
      Real.sin θ ^ 2 = ratioDerivative θ
    rw [ratioDerivative]
    field_simp
  exact hh.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hw.1 hw.2) fun _ hx => capPrime_interior hx)

theorem capPrime_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2) (hab : a ≤ b) :
    |capPrime b - capPrime a| ≤ pi / 4 * (b - a) := by
  rcases hab.eq_or_lt with he | hl
  · rw [he, sub_self, sub_self, abs_zero, mul_zero]
  have hi {x : ℝ} (h : x ∈ Set.Ioo a b) : x ∈ Set.Ioo (0 : ℝ) 2 :=
    ⟨ha.trans_lt h.1,h.2.trans_le hb⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope capPrime
    (fun x => ratioDerivative (Real.arccos (1 - x / 2))) hl capPrime_continuous.continuousOn
    (fun _ hx => capPrime_rate (hi hx))
  obtain ⟨h₀,h₂⟩ := ratioDerivative_bounds
    (Real.arccos_pos.mpr (by linarith [(hi hc).1] : 1 - c / 2 < 1))
    (Real.arccos_lt_pi_div_two.mpr (by linarith [(hi hc).2]))
  rw [← (eq_div_iff (sub_pos.mpr hl).ne').mp he, abs_mul, abs_of_nonneg h₀,
    abs_of_pos (sub_pos.mpr hl)]
  exact mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr hl).le

def toCap (x : ℝ) : ℝ := max 0 (min 2 x)

theorem capPrime_clamp (x : ℝ) : capPrime (toCap x) = capPrime x := by
  rcases le_or_gt x 2 with hl | hr
  · rw [toCap, min_eq_right hl]
    rcases le_total 0 x with hp | hn
    · rw [max_eq_right hp]
    · rw [max_eq_left hn, capPrime, capPrime, Real.arccos_of_one_le
        (le_trans (by linarith : 1 ≤ 1 - x / 2) (le_max_right 0 _))]
      norm_num
  · rw [toCap, min_eq_left hr.le, max_eq_right (by norm_num : (0 : ℝ) ≤ 2),
      capPrime_tail le_rfl, capPrime_tail hr.le]

theorem capPrime_ordered {a b : ℝ} (h : a ≤ b) :
    |capPrime b - capPrime a| ≤ pi / 4 * (b - a) := by
  have hi : toCap a ≤ toCap b := max_le_max le_rfl (min_le_min le_rfl h)
  have hs : toCap b - toCap a ≤ b - a := by
    unfold toCap
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rw [← capPrime_clamp a, ← capPrime_clamp b]
  exact (capPrime_interval (le_max_left _ _) (max_le (by norm_num) (min_le_left _ _)) hi).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))

theorem capPrime_lipschitz (x y : ℝ) :
    |capPrime x - capPrime y| ≤ pi / 4 * |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact capPrime_ordered h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact capPrime_ordered h

end SeedCore.V5.B1Restrict
