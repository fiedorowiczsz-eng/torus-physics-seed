import SeedCore.V5.Green.B8DeltaPointMean

/-!
Physical units for the kernel discrepancy. The constants are independent
of both the grid resolution and the physical side length. The sample
point need only be within two mesh widths of the comparison point.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {y : R3}

theorem unit_point_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 8 ≤ k + 1 → ∀ p : Cube k,
      |scaledGreen (periodMesh 1 k) p - periodicGreen 1 (grid (periodMesh 1 k) p)| ≤
        C * periodMesh 1 k / siteRadius (periodMesh 1 k) p ^ 2 := by
  obtain ⟨A, ha, hA⟩ := centered_point_rate
  obtain ⟨B, hb, hB⟩ := sampled_mean_rate
  refine ⟨A + 4 * B, by positivity, ?_⟩
  intro k hk p
  let h := periodMesh 1 k
  have hh := periodMesh_pos one_pos k
  have hw := periodMesh_width 1 k
  have hs := unit_mesh_small hk
  have he := hA k h hh hw hs p
  have hp := siteRadius_pos hh p
  rw [le_div_iff₀ (by positivity)] at he
  rw [abs_sub_comm, le_div_iff₀ (by positivity)]
  have hu := abs_sub_le (periodicGreen 1 (grid h p))
    (periodicGreen 1 (grid h p) - gridMean k h (periodicGreen 1)) (scaledGreen h p)
  rw [sub_sub_cancel] at hu
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  rw [add_mul]
  have ht := mul_le_mul (hB k hk) (pow_le_pow_left₀ hp.le (unit_siteRadius_le hh hw hs p) 2)
    (sq_nonneg _) (by positivity)
  change _ ≤ (A + 4 * B) * h
  change _ ≤ B * h * (2 : ℝ) ^ 2 at ht
  linarith

theorem unit_interpolation_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 8 ≤ k + 1 →
      ∀ p : Cube k, ∀ y : R3, y ∈ periodInterior 1 → y ≠ 0 →
        ‖grid (periodMesh 1 k) p - y‖ ≤ 2 * periodMesh 1 k →
        |scaledGreen (periodMesh 1 k) p - torusGreen 1 y| * ‖y‖ ^ 2 ≤ C * periodMesh 1 k := by
  obtain ⟨A, ha, hA⟩ := centered_interpolation_rate
  obtain ⟨B, hb, hB⟩ := sampled_mean_rate
  refine ⟨A + B, by positivity, ?_⟩
  intro k hk p y hy hn hd
  let z := scaledGreen (periodMesh 1 k) p - torusGreen 1 y
  let M := gridMean k (periodMesh 1 k) (periodicGreen 1)
  have he : |z| ≤ |z + M| + |M| := by simpa only [add_sub_cancel_right] using abs_sub (z + M) M
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_
  rw [add_mul, add_mul A B]
  refine add_le_add (hA k hk p y hy hn hd) ?_
  have hh := periodMesh_pos one_pos k
  exact (mul_le_mul (hB k hk) (pow_le_one₀ (norm_nonneg _) (unit_interior_norm hy))
    (sq_nonneg _) (by positivity)).trans_eq (mul_one _)

theorem periodMesh_unit (L : ℝ) (k : ℕ) : periodMesh L k = L * periodMesh 1 k := by
  unfold periodMesh
  ring

theorem grid_period_unit (L : ℝ) (p : Cube k) :
    grid (periodMesh L k) p = L • grid (periodMesh 1 k) p := by
  simpa only [mul_one] using grid_period_scale 1 L p

theorem scaledGreen_period_unit (L : ℝ) (p : Cube k) :
    scaledGreen (periodMesh L k) p = scaledGreen (periodMesh 1 k) p / L := by
  simpa only [mul_one] using scaledGreen_period_scale 1 L p

theorem periodInterior_unit (hL : 0 < L) (hy : y ∈ periodInterior L) :
    L⁻¹ • y ∈ periodInterior 1 := by
  intro a
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_lt_iff₀ hL]
  linarith [hy a]

theorem scaledGreen_interpolation_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, 8 ≤ k + 1 →
      ∀ p : Cube k, ∀ y : R3, y ∈ periodInterior L → y ≠ 0 →
        ‖grid (periodMesh L k) p - y‖ ≤ 2 * periodMesh L k →
        |scaledGreen (periodMesh L k) p - torusGreen L y| * ‖y‖ ^ 2 ≤ C * periodMesh L k := by
  obtain ⟨C, hc, hC⟩ := unit_interpolation_rate
  refine ⟨C, hc, ?_⟩
  intro L hL k hk p y hy hn hd
  have hu := periodInterior_unit hL hy
  have hn' := smul_ne_zero (inv_ne_zero hL.ne') hn
  have hs := torusGreen_dilation one_pos hL hu hn'
  rw [mul_one, smul_inv_smul₀ hL.ne'] at hs
  have hd' : ‖grid (periodMesh 1 k) p - L⁻¹ • y‖ ≤ 2 * periodMesh 1 k := by
    apply (mul_le_mul_iff_right₀ hL).mp
    have hnorm (z : R3) : L * ‖z‖ = ‖L • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    rw [hnorm, smul_sub, smul_inv_smul₀ hL.ne', ← grid_period_unit,
      mul_left_comm L, ← periodMesh_unit]
    exact hd
  have he := mul_le_mul_of_nonneg_left (hC k hk p _ hu hn' hd') hL.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)] at he
  rw [scaledGreen_period_unit, hs, ← sub_div, abs_div, abs_of_pos hL, periodMesh_unit L k]
  convert he using 1 <;> field_simp

theorem torusGridKernel_point_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, 8 ≤ k + 1 →
      ∀ y : R3, y ∈ periodInterior L → y ≠ 0 →
        |torusGridKernel L k y - torusGreen L y| * ‖y‖ ^ 2 ≤ C * periodMesh L k := by
  obtain ⟨C, hc, hC⟩ := scaledGreen_interpolation_rate
  refine ⟨C, hc, ?_⟩
  intro L hL k hk y hy hn
  obtain ⟨p, hp, he⟩ := periodField_node hL k (mem_periodCell_of_abs_lt hy)
  rw [torusGridKernel, he]
  exact hC L hL k hk p y hy hn hp

end SeedCore.V5.B8Delta
