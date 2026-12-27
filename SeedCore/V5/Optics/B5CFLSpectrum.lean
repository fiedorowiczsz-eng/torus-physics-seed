import SeedCore.V5.Optics.B5CFLYee

/-!
Widmo po przedłużeniu skalarów z ℝ do ℂ. Zbiór wartości własnych tylko nad
ℝ pomijałby pary zespolone. Promień obliczamy dla całego kroku, również
powyżej progu, gdzie moduł największego pierwiastka wyznacza tempo wzrostu.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open Polynomial

/-- Większy moduł pierwiastka dla t = dt² μ > 4. -/
def growth (t : ℝ) : ℝ := t / 2 - 1 + Real.sqrt ((t / 2 - 1) ^ 2 - 1)

theorem growth_gt_one {t : ℝ} (ht : 4 < t) : 1 < growth t := by
  unfold growth
  linarith [Real.sqrt_nonneg ((t / 2 - 1) ^ 2 - 1)]

theorem growth_mono {s t : ℝ} (hs : 4 < s) (hst : s ≤ t) :
    growth s ≤ growth t := by
  unfold growth
  have h : s / 2 - 1 ≤ t / 2 - 1 := by linarith
  exact add_le_add h (Real.sqrt_le_sqrt (sub_le_sub_right
    (pow_le_pow_left₀ (by linarith) h 2) 1))

/-- Każdy pierwiastek czynnika w paśmie 0 ≤ t ≤ 4 leży na okręgu jednostkowym. -/
theorem modal_root_unit {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 4) {z : ℂ}
    (h : z ^ 2 - ((2 - t : ℝ) : ℂ) * z + 1 = 0) : ‖z‖ = 1 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [sq] at hr hi
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    rcases eq_or_ne z.im 0 with hz | hz
    · rw [hz] at hr ⊢
      have hdisc : (2 - t) ^ 2 ≤ 4 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]
      have hc : (2 * z.re - (2 - t)) ^ 2 + (4 - (2 - t) ^ 2) = 0 := by
        linear_combination 4 * hr
      have hd : (2 * z.re - (2 - t)) ^ 2 = 0 := by
        linarith [sq_nonneg (2 * z.re - (2 - t))]
      have hlin := sq_eq_zero_iff.mp hd
      linear_combination z.re * hlin - hr
    · have hprod : (2 * z.re - (2 - t)) * z.im = 0 := by linear_combination hi
      have hlin := (mul_eq_zero.mp hprod).resolve_right hz
      linear_combination z.re * hlin - hr
  have hs : ‖z‖ ^ 2 = 1 := by linarith [Complex.sq_norm_sub_sq_re z]
  nlinarith [norm_nonneg z]

theorem modal_factor_over {t : ℝ} (ht : 4 < t) (z : ℂ) :
    z ^ 2 - ((2 - t : ℝ) : ℂ) * z + 1 =
      (z + (growth t : ℂ)) * (z + ((t / 2 - 1 - Real.sqrt ((t / 2 - 1) ^ 2 - 1) : ℝ) : ℂ)) := by
  have hq : 1 < t / 2 - 1 := by linarith
  have hr := Real.sq_sqrt (show 0 ≤ (t / 2 - 1) ^ 2 - 1 by nlinarith)
  have hc := congrArg Complex.ofReal hr
  unfold growth
  push_cast at hc ⊢
  linear_combination hc

theorem modal_root_over {t : ℝ} (ht : 4 < t) {z : ℂ}
    (h : z ^ 2 - ((2 - t : ℝ) : ℂ) * z + 1 = 0) : ‖z‖ ≤ growth t := by
  rw [modal_factor_over ht] at h
  rcases mul_eq_zero.mp h with h | h
  · rw [eq_neg_of_add_eq_zero_left h, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans zero_lt_one (growth_gt_one ht))]
  · rw [eq_neg_of_add_eq_zero_left h, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_le]
    unfold growth
    constructor <;> linarith [Real.sqrt_nonneg ((t / 2 - 1) ^ 2 - 1)]

namespace Medium

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

theorem yee_spectrum_iff (dt : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((M.yee dt).baseChange ℂ) ↔
      ∃ i : ModeIndex n, z ^ 2 - ((2 - dt ^ 2 * M.eigenvalue i : ℝ) : ℂ) * z + 1 = 0 := by
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot,
    LinearMap.charpoly_baseChange, yee_charpoly]
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    Complex.coe_algebraMap, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]

theorem yee_one_mem (dt : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ ((M.yee dt).baseChange ℂ) := by
  obtain ⟨i, hi⟩ := M.zero_mode
  rw [yee_spectrum_iff]
  exact ⟨i, by norm_num [hi]⟩

theorem yee_neg_one_critical {dt : ℝ} (h : dt ^ 2 * M.lambdaMax = 4) :
    (-1 : ℂ) ∈ spectrum ℂ ((M.yee dt).baseChange ℂ) := by
  rw [yee_spectrum_iff]
  refine ⟨topIndex n, ?_⟩
  change (-1 : ℂ) ^ 2 - ((2 - dt ^ 2 * M.lambdaMax : ℝ) : ℂ) * (-1) + 1 = 0
  rw [h]
  norm_num

theorem yee_unit_spectrum {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((M.yee dt).baseChange ℂ)) : ‖z‖ = 1 := by
  obtain ⟨i, hi⟩ := (M.yee_spectrum_iff dt z).mp hz
  exact modal_root_unit (mul_nonneg (sq_nonneg _) (M.eigenvalue_nonneg i))
    ((mul_le_mul_of_nonneg_left (M.eigenvalue_le_max i) (sq_nonneg dt)).trans h) hi

/-- Promień spektralny całego kroku także na granicy równa się jeden. -/
theorem yee_radius_one {dt : ℝ} (h : dt ^ 2 * M.lambdaMax ≤ 4) :
    spectralRadius ℂ ((M.yee dt).baseChange ℂ) = 1 := by
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup_le fun z => iSup_le fun hz => ?_
    rw [← ofReal_norm, M.yee_unit_spectrum h hz, ENNReal.ofReal_one]
  · refine le_iSup_of_le (1 : ℂ) (le_iSup_of_le (M.yee_one_mem dt) ?_)
    simp

theorem yee_growing_mem {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) :
    -(growth (dt ^ 2 * M.lambdaMax) : ℂ) ∈ spectrum ℂ ((M.yee dt).baseChange ℂ) := by
  rw [yee_spectrum_iff]
  refine ⟨topIndex n, ?_⟩
  let z := -(growth (dt ^ 2 * M.lambdaMax) : ℂ)
  change z ^ 2 - ((2 - dt ^ 2 * M.lambdaMax : ℝ) : ℂ) * z + 1 = 0
  rw [modal_factor_over h]
  simp [z]

/-- Powyżej progu moduł najszybciej rosnącego mnożnika jest osiągnięty. -/
theorem yee_radius_over {dt : ℝ} (h : 4 < dt ^ 2 * M.lambdaMax) :
    spectralRadius ℂ ((M.yee dt).baseChange ℂ) =
      ENNReal.ofReal (growth (dt ^ 2 * M.lambdaMax)) := by
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup_le fun z => iSup_le fun hz => ?_
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨i, hi⟩ := (M.yee_spectrum_iff dt z).mp hz
    rcases le_or_gt (dt ^ 2 * M.eigenvalue i) 4 with hlo | hhi
    · rw [modal_root_unit (mul_nonneg (sq_nonneg _) (M.eigenvalue_nonneg i)) hlo hi]
      exact (growth_gt_one h).le
    · exact (modal_root_over hhi hi).trans (growth_mono hhi
        (mul_le_mul_of_nonneg_left (M.eigenvalue_le_max i) (sq_nonneg dt)))
  · refine le_iSup_of_le (-(growth (dt ^ 2 * M.lambdaMax) : ℂ))
      (le_iSup_of_le (M.yee_growing_mem h) ?_)
    rw [← ofReal_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans zero_lt_one (growth_gt_one h))]

theorem yee_radius_gt_one_iff (dt : ℝ) :
    1 < spectralRadius ℂ ((M.yee dt).baseChange ℂ) ↔ 4 < dt ^ 2 * M.lambdaMax := by
  rcases le_or_gt (dt ^ 2 * M.lambdaMax) 4 with h | h
  · rw [M.yee_radius_one h]
    exact iff_of_false (lt_irrefl _) (not_lt.mpr h)
  · rw [M.yee_radius_over h, ← ENNReal.ofReal_one]
    exact iff_of_true (ENNReal.ofReal_lt_ofReal_iff (by linarith [growth_gt_one h]) |>.mpr
      (growth_gt_one h)) h

end Medium
end SeedCore.V5.B5CFL
