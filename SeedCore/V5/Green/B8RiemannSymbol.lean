import SeedCore.V5.Green.B8RiemannCells
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp

/-!
# The singular Fourier multiplier of the positive cubic lattice Laplacian

The reciprocal of the symbol is locally integrable in dimension three.
The same majorant works for the cell interpolants, including the cell
containing the omitted mode.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

/-- The exponent uses cycles, so the measure of the Brillouin zone is one. -/
def wave (x : Site) (ξ : Freq) : ℂ :=
  Complex.exp (↑(2 * π * ∑ i, ξ i * (x i : ℝ)) * Complex.I)

/-- Nearest-neighbor symbol in lattice units. -/
def symbol (ξ : Freq) : ℝ := ∑ i, 4 * Real.sin (π * ξ i) ^ 2

/-- At the origin the value is zero, corresponding to removal of the constant mode. -/
def mode (x : Site) (ξ : Freq) : ℂ := wave x ξ / (symbol ξ : ℂ)

/-- A common majorant in the maximum norm. -/
def envelope (ξ : Freq) : ℝ := 1 / (4 * ‖ξ‖ ^ 2)

variable {ξ : Freq} {N : ℕ}

theorem symbol_cos (ξ : Freq) :
    symbol ξ = ∑ i, (2 - 2 * Real.cos (2 * π * ξ i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Real.cos_two_mul_eq_one_sub]
  ring

theorem symbol_zero : symbol 0 = 0 := by simp [symbol]

theorem symbol_nonneg (ξ : Freq) : 0 ≤ symbol ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem wave_norm (x : Site) (ξ : Freq) : ‖wave x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem mode_zero (x : Site) : mode x 0 = 0 := by simp [mode, symbol_zero]

theorem mode_norm (x : Site) (ξ : Freq) : ‖mode x ξ‖ = 1 / symbol ξ := by
  rw [mode, norm_div, wave_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (symbol_nonneg ξ)]

theorem norm_le_half (h : ξ ∈ zone) : ‖ξ‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨hl, hu⟩ := mem_zone.mp h i
  exact ⟨by linarith, hu.le⟩

theorem axis_lower {t : ℝ} (ht : |t| ≤ 1 / 2) :
    16 * t ^ 2 ≤ 4 * Real.sin (π * t) ^ 2 := by
  have hp := Real.pi_pos
  have ht' : |π * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  have h := Real.mul_abs_le_abs_sin ht'
  rw [abs_mul, abs_of_pos hp, show 2 / π * (π * |t|) = 2 * |t| by field_simp] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, sq_abs] at hs
  linarith

theorem symbol_lower (h : ξ ∈ zone) : 16 * ‖ξ‖ ^ 2 ≤ symbol ξ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖ξ j‖)
    Finset.univ_nonempty
  have he : ‖ξ‖ = ‖ξ i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hi j (Finset.mem_univ _))
    (norm_le_pi_norm ξ i)
  have ht := norm_le_half h
  rw [he, Real.norm_eq_abs] at ht
  rw [he, Real.norm_eq_abs, sq_abs]
  exact (axis_lower ht).trans (Finset.single_le_sum (f := fun j => 4 * Real.sin (π * ξ j) ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))

theorem symbol_upper (ξ : Freq) : symbol ξ ≤ 4 * π ^ 2 * ∑ i, ξ i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Real.sin_sq_le_sq (x := π * ξ i)
  rw [mul_pow] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem symbol_pos (h : ξ ∈ zone) (h0 : ξ ≠ 0) : 0 < symbol ξ := by
  have hp := norm_pos_iff.mpr h0
  exact lt_of_lt_of_le (by positivity) (symbol_lower h)

theorem symbol_eq_zero_iff (h : ξ ∈ zone) : symbol ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro hs
    by_contra hn
    exact (symbol_pos h hn).ne' hs
  · rintro rfl
    exact symbol_zero

theorem wave_continuous (x : Site) : Continuous (wave x) := by
  unfold wave
  fun_prop

theorem symbol_continuous : Continuous symbol := by
  unfold symbol
  fun_prop

theorem mode_continuousAt (x : Site) (h : ξ ∈ zone) (h0 : ξ ≠ 0) :
    ContinuousAt (mode x) ξ := by
  exact (wave_continuous x).continuousAt.div
    (Complex.continuous_ofReal.comp symbol_continuous).continuousAt
    (Complex.ofReal_ne_zero.mpr (symbol_pos h h0).ne')

theorem mode_measurable (x : Site) : Measurable (mode x) :=
  (wave_continuous x).measurable.div (Complex.continuous_ofReal.comp symbol_continuous).measurable

theorem envelope_integrable : IntegrableOn envelope zone := by
  have hd : Module.finrank ℝ Freq = 3 := by simp [Freq]
  have hi : IntegrableOn envelope (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (by rw [hd]; norm_num)
      (α := 2) (C := 1 / 4) (by rw [hd]; norm_num) ?_ ?_
    · refine Eventually.of_forall fun y => ?_
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, envelope, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * ‖y‖ ^ 2))]
      exact le_of_eq (by simp only [one_div, mul_inv])
    · exact (show Measurable envelope by unfold envelope; fun_prop).aestronglyMeasurable
  exact hi.mono_set fun y h => mem_ball_zero_iff.mpr (lt_of_le_of_lt (norm_le_half h)
    (by norm_num))

theorem mode_le_envelope (x : Site) (h : ξ ∈ zone) (h0 : ξ ≠ 0) :
    ‖mode x ξ‖ ≤ envelope ξ := by
  have hn := norm_pos_iff.mpr h0
  rw [mode_norm, envelope]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [symbol_lower h, sq_nonneg ‖ξ‖])

theorem node_mode_le_envelope (x : Site) {k : Grid N} (h : ξ ∈ cell k) (h0 : ξ ≠ 0) :
    ‖mode x (node k)‖ ≤ envelope ξ := by
  by_cases hk : node k = 0
  · rw [hk, mode_zero, norm_zero, envelope]
    positivity
  have hn := norm_pos_iff.mpr h0
  have hr := pow_le_pow_left₀ (norm_nonneg ξ) (norm_le_twice_node h hk) 2
  rw [mode_norm, envelope]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [symbol_lower (node_mem_zone k)])

theorem ae_zone_nonzero : ∀ᵐ ξ ∂(volume.restrict zone), ξ ∈ zone ∧ ξ ≠ 0 := by
  have hz : ∀ᵐ ξ : Freq ∂volume, ξ ≠ 0 := by simp [ae_iff]
  exact (ae_restrict_mem zone_measurable).and (ae_restrict_of_ae hz)

theorem mode_integrable (x : Site) : IntegrableOn (mode x) zone := by
  refine Integrable.mono' envelope_integrable (mode_measurable x).aestronglyMeasurable ?_
  filter_upwards [ae_zone_nonzero] with ξ h
  exact mode_le_envelope x h.1 h.2

end SeedCore.V5.B8Riemann

end
