import SeedCore.V5.Green.B8DeltaPointRate
import SeedCore.V5.Green.B8DeltaModelInterpolation

/-!
The singular sample mean is controlled without differentiating at the
pole. Integrate the centered discrepancy, using the zero mean of both
the exact periodic Green function and the finite SEED interpolation.
-/

set_option autoImplicit false

noncomputable section

open Real MeasureTheory Filter
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {h L : ℝ} {k : ℕ}

theorem torusGridKernel_zero_mean (hL : 0 < L) (k : ℕ) :
    (∫ y in periodCell L, torusGridKernel L k y) = 0 := by
  rw [torusGridKernel, periodField_integral hL, ← Finset.mul_sum]
  simp only [scaledGreen, pointGreen, ← Finset.sum_div, chargeGreen_zero_mean,
    zero_div, mul_zero]

theorem torusGridKernel_centered_mean (k : ℕ) (M : ℝ) :
    (∫ y in periodCell 1, torusGridKernel 1 k y - torusGreen 1 y + M) = M := by
  have hi := memLp_one_iff_integrable.mp
    (memLp_torusGridKernel one_pos k one_ne_zero ENNReal.one_ne_top (by norm_num))
  have hm : IntegrableOn (fun _ : R3 ↦ M) (periodCell 1) volume :=
    integrableOn_const (by rw [volume_periodCell]; finiteness)
  have he : IntegrableOn (fun y ↦ torusGridKernel 1 k y - torusGreen 1 y) (periodCell 1) volume :=
    hi.sub (integrable_torusGreen one_pos)
  rw [integral_add he hm,
    integral_sub hi (integrable_torusGreen one_pos), torusGridKernel_zero_mean one_pos,
    torusGreen_zero_mean one_pos, setIntegral_const, measureReal_def, volume_periodCell,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal one_pos.le, one_pow, one_smul,
    sub_zero, zero_add]

theorem unit_mesh_small (hk : 8 ≤ k + 1) : periodMesh 1 k ≤ 1 / 8 := by
  have hn : (8 : ℝ) ≤ k + 1 := by exact_mod_cast hk
  exact one_div_le_one_div_of_le (by norm_num) hn

theorem unit_node_proximity {y : R3} (p : Cube k) (hd : ‖grid h p - y‖ ≤ 2 * h) :
    ‖y‖ ≤ 2 * siteRadius h p := by
  have he := norm_sub_norm_le y (grid h p)
  rw [norm_sub_rev] at he
  unfold siteRadius
  linarith [norm_nonneg (grid h p)]

theorem centered_interpolation_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 8 ≤ k + 1 →
      ∀ p : Cube k, ∀ y : R3, y ∈ periodInterior 1 → y ≠ 0 →
        ‖grid (periodMesh 1 k) p - y‖ ≤ 2 * periodMesh 1 k →
        |scaledGreen (periodMesh 1 k) p - torusGreen 1 y +
          gridMean k (periodMesh 1 k) (periodicGreen 1)| * ‖y‖ ^ 2 ≤ C * periodMesh 1 k := by
  obtain ⟨A, ha, hA⟩ := centered_point_rate
  obtain ⟨B, hb, hB⟩ := periodicGreen_interpolation
  refine ⟨4 * A + B, by positivity, ?_⟩
  intro k hk p y hy hn hd
  let h := periodMesh 1 k
  have hh := periodMesh_pos one_pos k
  have hw := periodMesh_width 1 k
  have he := hA k h hh hw (unit_mesh_small hk) p
  have ht := hB k h hh hw p y hy hn hd
  have hp := siteRadius_pos hh p
  rw [le_div_iff₀ (by positivity)] at he
  have hu := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (unit_node_proximity p hd) 2)
    (abs_nonneg (periodicGreen 1 (grid h p) - gridMean k h (periodicGreen 1) - scaledGreen h p))
  rw [mul_pow, ← mul_assoc, mul_right_comm] at hu
  rw [show scaledGreen (periodMesh 1 k) p - torusGreen 1 y +
      gridMean k (periodMesh 1 k) (periodicGreen 1) =
    (periodicGreen 1 (grid h p) - torusGreen 1 y) -
      (periodicGreen 1 (grid h p) - gridMean k h (periodicGreen 1) - scaledGreen h p) by
        unfold h; ring]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg _)).trans ?_
  rw [add_mul]
  change _ ≤ (4 * A + B) * h
  change _ ≤ _ * siteRadius h p ^ 2 * 2 ^ 2 at hu
  linarith

theorem sampled_mean_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 8 ≤ k + 1 →
      |gridMean k (periodMesh 1 k) (periodicGreen 1)| ≤ C * periodMesh 1 k := by
  obtain ⟨A, ha, hA⟩ := centered_interpolation_rate
  have hi : IntegrableOn (fun y ↦ green y ^ 2) (periodCell 1) volume :=
    (memLp_green_compact (p := 2) (isCompact_closedBall (0 : R3) 1) two_ne_zero ENNReal.ofNat_ne_top
      (by norm_num)).integrable_sq.mono_measure
        (Measure.restrict_mono (periodCell_subset_closedBall 1) le_rfl)
  have hn : 0 ≤ ∫ y in periodCell 1, green y ^ 2 := integral_nonneg (fun _ ↦ sq_nonneg _)
  refine ⟨A * (4 * π) ^ 2 * (∫ y in periodCell 1, green y ^ 2), by positivity, ?_⟩
  intro k hk
  let h := periodMesh 1 k
  let M := gridMean k h (periodicGreen 1)
  change |M| ≤ _ * h
  rw [← Real.norm_eq_abs, ← torusGridKernel_centered_mean k M]
  refine (norm_integral_le_of_norm_le (hi.const_mul (A * h * (4 * π) ^ 2)) ?_).trans_eq ?_
  · filter_upwards [periodCell_ae_interior 1, (volume.restrict (periodCell 1)).ae_ne (0 : R3)]
      with y hy hn'
    obtain ⟨p, hp, he⟩ := periodField_node one_pos k (mem_periodCell_of_abs_lt hy)
    rw [torusGridKernel, he, Real.norm_eq_abs]
    have hu := hA k hk p y hy hn' hp
    have hr := norm_pos_iff.mpr hn'
    rw [← le_div_iff₀ (by positivity)] at hu
    exact hu.trans_eq (by unfold green h; field_simp)
  · rw [integral_const_mul]
    ring

end SeedCore.V5.B8Delta
