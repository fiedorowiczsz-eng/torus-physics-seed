import SeedCore.V5.Green.B8DeltaQuadrature
import SeedCore.V5.Green.B8DeltaShellScale

/-!
Second-order quadrature for a compact test, with no factor of the
period volume. Only cells meeting the support of the shifted test
contribute to the symmetric Taylor remainder.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace SeedCore.V5.B8Delta

variable {φ : R3 → ℝ} {M R h : ℝ} {k : ℕ}

theorem symmetric_sum_error (hh : 0 < h) (hh' : h ≤ 1) (hr : 0 ≤ R)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M) (u : R3) (hu : ‖u‖ ≤ 2 * h) (k : ℕ) :
    ‖(∑ i : Cube k, φ (grid h i + u)) + (∑ i : Cube k, φ (grid h i - u)) -
      2 * ∑ i : Cube k, φ (grid h i)‖ * h ^ 3 ≤ (2 * (R + 2) + 3) ^ 3 * (4 * M * h ^ 2) := by
  have hm := (norm_nonneg _).trans (hM 0)
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine norm_grid_sum_le hh hh' (by positivity) ?_ (by positivity) ?_
  · intro i hi
    have hu' := norm_sub_norm_le (grid h i) (-u)
    rw [norm_neg, sub_neg_eq_add] at hu'
    rw [hs _ (by linarith), hs _ (by linarith [norm_sub_norm_le (grid h i) u]),
      hs _ (by linarith)]
    ring
  · intro i
    rw [Real.norm_eq_abs]
    exact (symmetric_second_spatial hφ hM _ u).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hm).trans_eq (by ring))

theorem compact_quadrature (hh : 0 < h) (hh' : h ≤ 1) (hr : 0 ≤ R)
    (hk : R + 2 * h ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M) :
    |(∑ i : Cube k, φ (grid h i)) * h ^ 3 - (∫ x, φ x)| ≤
      ((2 * (R + 2) + 3) ^ 3 * (2 * M)) * h ^ 2 := by
  let A := cell h (center k)
  let T := ∑ i : Cube k, φ (grid h i)
  let P := fun u ↦ ∑ i : Cube k, φ (grid h i + u)
  let Q := fun u ↦ ∑ i : Cube k, φ (grid h i - u)
  let B := (2 * (R + 2) + 3) ^ 3 * (4 * M * h ^ 2)
  have hv : volume.real A = h ^ 3 := by
    rw [measureReal_def, volume_cell, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le]
  have hfin : volume A ≠ ⊤ := by unfold A; rw [volume_cell]; finiteness
  have hi := hφ.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have hiP : IntegrableOn P A volume :=
    integrable_finsetSum _ fun i _ ↦ (hi.comp_add_left (grid h i)).restrict
  have hiQ : IntegrableOn Q A volume :=
    integrable_finsetSum _ fun i _ ↦ (hi.comp_sub_left (grid h i)).restrict
  have heP : (∫ u in A, P u) = ∫ x, φ x :=
    integral_shifted_samples hh (show R ≤ (↑(k / 2) : ℝ) * h by linarith) hs hi
  have heQ : (∫ u in A, Q u) = ∫ x, φ x := integral_shifted_samples_neg hh hk hs hi
  have hb : ∀ᵐ u ∂volume.restrict A, ‖P u + Q u - 2 * T‖ ≤ B / h ^ 3 := by
    filter_upwards [ae_restrict_mem (measurableSet_cell h (center k))] with u hu
    have hu' := cell_distance hh hu
    rw [grid_center, zero_sub, norm_neg] at hu'
    exact (le_div_iff₀ (by positivity)).mpr (symmetric_sum_error hh hh' hr hs hφ hM u hu' k)
  have hiPQ : IntegrableOn (fun u ↦ P u + Q u) A volume := hiP.add hiQ
  have he : ‖∫ u in A, P u + Q u - 2 * T‖ ≤ ∫ _ in A, B / h ^ 3 :=
    norm_integral_le_of_norm_le (integrableOn_const hfin) hb
  rw [Real.norm_eq_abs, integral_sub hiPQ (integrableOn_const (C := 2 * T) hfin),
    integral_add hiP hiQ, heP, heQ, setIntegral_const, setIntegral_const, hv,
    smul_eq_mul, smul_eq_mul, mul_div_cancel₀ _ (by positivity), abs_le] at he
  change |T * h ^ 3 - _| ≤ _
  unfold B at he
  rw [abs_le]
  constructor <;> linarith

end SeedCore.V5.B8Delta
