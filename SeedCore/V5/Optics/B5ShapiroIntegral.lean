import SeedCore.L5_WeakFieldOpticsIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Symetryczny odcinek przejścia. Lewa suma na `N` komórkach jest tu dokładnie
regułą trapezów, ponieważ wartości jądra na obu końcach są równe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology Set
open SeedCore.L5_WeakFieldOpticsIntegrals

/-- N punktów od `-L` do `L-2L/N` dla dodatniego `N`. -/
def radialNodes (L : ℝ) (N : ℕ) : List ℝ :=
  -L :: (List.range (N - 1)).map (fun i : ℕ => -L + ((i : ℝ) + 1) * (L - -L) / N)

theorem radialNodes_length (L : ℝ) {N : ℕ} (hN : 0 < N) : (radialNodes L N).length = N := by
  simp [radialNodes, Nat.sub_add_cancel hN]

private theorem list_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem radial_trapezoid (γ GM b L : ℝ) (N : ℕ) :
    2 * L / N * ((radialNodes L N).map (shapiroIntegrand γ GM b)).sum =
      trapezoidal_integral (shapiroIntegrand γ GM b) N (-L) L := by
  have he : shapiroIntegrand γ GM b (-L) = shapiroIntegrand γ GM b L := by
    rw [shapiroIntegrand, shapiroIntegrand, neg_sq]
  rw [radialNodes, List.map_cons, List.sum_cons, List.map_map, list_sum_range,
    trapezoidal_integral, he, add_self_div_two, show 2 * L = L - -L by ring]
  rfl

private theorem radius_derivative {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun z => √(z ^ 2 + b ^ 2)) (x / √(x ^ 2 + b ^ 2)) x := by
  have hp : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  refine ((((hasDerivAt_id' x).pow 2).add_const (b ^ 2)).sqrt hp).congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

theorem kernel_derivative (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (shapiroIntegrand γ GM b)
      (-((1 + γ) * GM) * x / (√(x ^ 2 + b ^ 2)) ^ 3) x := by
  have hr : 0 < √(x ^ 2 + b ^ 2) := by positivity
  refine ((hasDerivAt_const x ((1 + γ) * GM)).div (radius_derivative hb x) hr.ne').congr_deriv ?_
  field_simp
  ring

theorem kernel_second (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    iteratedDeriv 2 (shapiroIntegrand γ GM b) x =
      (1 + γ) * GM * (2 * x ^ 2 - b ^ 2) / (√(x ^ 2 + b ^ 2)) ^ 5 := by
  let c := (1 + γ) * GM
  have hd : deriv (shapiroIntegrand γ GM b) = fun z => -c * z / (√(z ^ 2 + b ^ 2)) ^ 3 :=
    funext fun z => (kernel_derivative γ GM hb z).deriv
  have hp : 0 < √(x ^ 2 + b ^ 2) := by positivity
  have h' := (((hasDerivAt_id' x).const_mul (-c)).div ((radius_derivative hb x).pow 3)
    (pow_ne_zero 3 hp.ne')).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  refine h'.trans ?_
  simp only [Pi.pow_apply, c, mul_one]
  rw [show 2 * x ^ 2 - b ^ 2 = 3 * x ^ 2 - (√(x ^ 2 + b ^ 2)) ^ 2 by
    rw [Real.sq_sqrt (by positivity)]; ring]
  field_simp
  ring

/-- Ostre oszacowanie drugiej pochodnej. Równość modułów zachodzi w zerze. -/
theorem kernel_second_bound (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    |iteratedDeriv 2 (shapiroIntegrand γ GM b) x| ≤ |(1 + γ) * GM| / b ^ 3 := by
  let r := √(x ^ 2 + b ^ 2)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hbr : b ≤ r := by nlinarith [sq_nonneg x]
  have hnum : |2 * x ^ 2 - b ^ 2| * b ^ 2 ≤ r ^ 4 := by
    have hmul : |2 * x ^ 2 - b ^ 2| * b ^ 2 = |(2 * x ^ 2 - b ^ 2) * b ^ 2| := by
      rw [abs_mul, abs_of_pos (pow_pos hb 2)]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul r, hr2, hmul, abs_le]
    constructor <;> nlinarith [sq_nonneg (x ^ 2), sq_nonneg (b ^ 2),
      mul_nonneg (sq_nonneg x) (sq_nonneg b)]
  have hm : |2 * x ^ 2 - b ^ 2| * b ^ 3 ≤ r ^ 5 := by
    rw [pow_succ b 2, ← mul_assoc, pow_succ r 4]
    exact mul_le_mul hnum hbr hb.le (by positivity)
  rw [kernel_second γ GM hb, abs_div, abs_mul, abs_of_pos (pow_pos hr 5),
    div_le_div_iff₀ (pow_pos hr 5) (pow_pos hb 3), mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

theorem radial_sum_error (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) :
    |2 * L / N * ((radialNodes L N).map (shapiroIntegrand γ GM b)).sum -
      shapiroIntegral γ GM b L| ≤
      (2 * L) ^ 3 * (|(1 + γ) * GM| / b ^ 3) / (12 * (N : ℝ) ^ 2) := by
  have hf : ContDiff ℝ 2 (shapiroIntegrand γ GM b) := by
    unfold shapiroIntegrand
    apply ContDiff.div contDiff_const
    · exact ContDiff.sqrt (by fun_prop) (fun x => by positivity)
    · intro x
      positivity
  rw [radial_trapezoid, shapiroIntegral]
  have hne : -L ≠ L := by linarith
  have hh (x : ℝ) :
      |iteratedDerivWithin 2 (shapiroIntegrand γ GM b) (uIcc (-L) L) x| ≤
        |(1 + γ) * GM| / b ^ 3 := by
    by_cases hx : x ∈ uIcc (-L) L
    · rw [iteratedDerivWithin_eq_iteratedDeriv (n := 2) (uniqueDiffOn_uIcc hne)
        (by simpa using hf.contDiffAt) hx]
      exact kernel_second_bound γ GM hb x
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure
        (by rwa [isClosed_uIcc.closure_eq]), abs_zero]
      positivity
  have he := trapezoidal_error_le_of_c2 hf.contDiffOn hh hN
  rw [show L - -L = 2 * L by ring, abs_of_pos (by positivity : 0 < 2 * L)] at he
  exact he

theorem radial_sum_limit (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun N : ℕ => 2 * L / N * ((radialNodes L N).map (shapiroIntegrand γ GM b)).sum)
      atTop (𝓝 (shapiroIntegral γ GM b L)) := by
  let C := (2 * L) ^ 3 * (|(1 + γ) * GM| / b ^ 3)
  have hz : Tendsto (fun N : ℕ => C / (12 * (N : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hu := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow 2
    simpa only [one_div, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      div_eq_mul_inv, one_mul, mul_inv, inv_pow, mul_assoc] using hu.const_mul (C / 12)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_eq_abs]
  exact radial_sum_error γ GM hb hL hN

end SeedCore.V5.B5Shapiro
