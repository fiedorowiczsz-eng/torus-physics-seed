import SeedCore.V5.Green.B8DeltaVolumePair

/-!
Physical error of the actual SEED inverse against free space. The
discretization error and the finite-period terms have independent
coefficients. The estimates are uniform over all directions of approach.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {R L h : ℝ} {k : ℕ} {f : R3 → ℝ}

theorem meshNewton_joint_far (hr : 1 ≤ R) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ L : ℝ, 64 * R ≤ L → ∀ k, periodMesh L k ≤ 1 → ∀ i : Cube k,
      L / 16 ≤ ‖grid (periodMesh L k) i‖ →
      |meshNewton k (periodMesh L k) f i - newton f (grid (periodMesh L k) i)| ≤ E / L := by
  obtain ⟨C, hb⟩ := hc.exists_bound_of_continuous hf
  have hc' := (norm_nonneg _).trans (hb 0)
  have hg := greenConstant_pos
  have hv : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hR : 0 < R := by linarith
  refine ⟨(2 * R + 3) ^ 3 * (64 * greenConstant * C) + 16 * (∫ y, ‖f y‖) / (2 * π),
    by positivity, ?_⟩
  intro L hL k hk i hi
  have hp : 0 < L := by linarith
  have hm := meshNewton_far (periodMesh_pos hp k) hk hR.le hs hb
    (by positivity : 0 < L / 64) (p := i) (by linarith)
  have hn := newton_far hf hc hs (by positivity : 0 < L / 16) (by linarith) hi
  exact (abs_sub _ _).trans ((add_le_add hm hn).trans_eq (by ring))

theorem meshNewton_period_coulomb_bound (hr : 1 ≤ R) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ ∀ L : ℝ, 64 * R ≤ L → ∀ k, periodMesh L k ≤ 1 →
      ∀ i : Cube k, |meshNewton k (periodMesh L k) f i - newton f (grid (periodMesh L k) i)| ≤
        D * periodMesh L k ^ 2 + E / L := by
  obtain ⟨D, hd, hu⟩ := meshNewton_uniform_period_bound hr hs hf hc
  obtain ⟨B, hb, hv⟩ := torusPotential_volume_bound
  obtain ⟨E, he, hw⟩ := meshNewton_joint_far hr hs hf.continuous hc
  let A := B * ∫ y, ‖f y‖
  refine ⟨D, max E A, hd, he.trans (le_max_left _ _), ?_⟩
  intro L hL k hk i
  have hp : 0 < L := by linarith
  by_cases hi : L / 16 ≤ ‖grid (periodMesh L k) i‖
  · exact (hw L hL k hk i hi).trans ((div_le_div_of_nonneg_right
      (le_max_left _ _) hp.le).trans (le_add_of_nonneg_left (by positivity)))
  have ht := hv L hp f hf.continuous hc R hs (grid (periodMesh L k) i) (by linarith)
  rw [div_mul_eq_mul_div] at ht
  exact (abs_sub_le _ _ _).trans (add_le_add (hu L hL k hk i)
    (ht.trans (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)))

/-- A joint bound in the original free mesh parameter h. -/
theorem meshNewton_joint_rate (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ D E L₀ : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ 0 < L₀ ∧ ∀ k : ℕ, ∀ h : ℝ,
      0 < h → h ≤ 1 → L₀ ≤ ((k : ℝ) + 1) * h → ∀ i : Cube k,
      |meshNewton k h f i - newton f (grid h i)| ≤
        D * h ^ 2 + E / (((k : ℝ) + 1) * h) := by
  obtain ⟨R, hr, hs⟩ := compact_test_radius hc
  obtain ⟨D, E, hd, he, hu⟩ := meshNewton_period_coulomb_bound hr hs hf hc
  refine ⟨D, E, 64 * R, hd, he, by linarith, ?_⟩
  intro k h _ hh hL i
  have hw : periodMesh (((k : ℝ) + 1) * h) k = h :=
    mul_div_cancel_left₀ _ (by positivity)
  have ht := hu _ hL k (by rwa [hw]) i
  rwa [hw] at ht

theorem meshNewton_volume_expansion (hr : 1 ≤ R) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ ∀ L : ℝ, 64 * R ≤ L → ∀ k, periodMesh L k ≤ 1 →
      ∀ i : Cube k, R + ‖grid (periodMesh L k) i‖ ≤ L / 8 →
      |meshNewton k (periodMesh L k) f i - newton f (grid (periodMesh L k) i) -
        volumeCorrection L f (grid (periodMesh L k) i)| ≤
          D * periodMesh L k ^ 2 + E * (R + ‖grid (periodMesh L k) i‖) ^ 4 / L ^ 5 := by
  obtain ⟨D, hd, hu⟩ := meshNewton_uniform_period_bound hr hs hf hc
  obtain ⟨B, hb, hv⟩ := torusPotential_volume_expansion
  have hv' : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨D, B * ∫ y, ‖f y‖, hd, by positivity, ?_⟩
  intro L hL k hk i hi
  have hp : 0 < L := by linarith
  have he := hv L hp f hf.continuous hc R hs (grid (periodMesh L k) i) hi
  rw [sub_sub]
  rw [sub_sub] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add (hu L hL k hk i) he).trans_eq (by ring))

theorem sampledPotential_volume_expansion (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ D E L₀ : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ 0 < L₀ ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      L₀ ≤ ((k : ℝ) + 1) * h →
      |sampledPotential k h f - (∫ y, green y * f y) -
        volumeCorrection (((k : ℝ) + 1) * h) f 0| ≤
          D * h ^ 2 + E / (((k : ℝ) + 1) * h) ^ 5 := by
  obtain ⟨R, hr, hs⟩ := compact_test_radius hc
  obtain ⟨D, E, hd, he, hu⟩ := meshNewton_volume_expansion hr hs hf hc
  refine ⟨D, E * R ^ 4, 64 * R, hd, by positivity, by linarith, ?_⟩
  intro k h hp hh hL
  have hw : periodMesh (((k : ℝ) + 1) * h) k = h := mul_div_cancel_left₀ _ (by positivity)
  have ht := hu _ hL k (by rwa [hw]) (center k) (by rw [grid_center, norm_zero]; linarith)
  simpa only [hw, meshNewton_center k hp, grid_center, newton_translate, add_zero, norm_zero] using ht

end SeedCore.V5.B8Delta
