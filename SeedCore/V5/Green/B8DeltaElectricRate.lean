import SeedCore.V5.Green.B8DeltaElectricStencil

/-!
Second-order weak consistency of link quadrature on a smooth compact
test, with the finite-volume term isolated. The coefficient uses the
exact axial flux bound and only a third derivative norm.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h R M : ℝ} {φ : R3 → ℝ}

theorem sampledLink_axis_error (hh : 0 < h) (hr : 0 ≤ R) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ)
    (hm : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M) (a : Fin 3) :
    |∑ i : Cube k, electro (n := side k) (pointGreen k) a i * linkDefect h φ a i| ≤
      (R + 32 * h) * M / 8 * h ^ 2 := by
  let T := R / h + 32
  have ht : 32 ≤ T := le_add_of_nonneg_left (by positivity)
  have he := gridBall_flux (k := k) ht (center k) 0 a
  simp only [zero_add] at he
  let g := fun i : Cube k ↦ electro (n := side k) (pointGreen k) a i
  have hu : (∑ i ∈ gridBall k 1 (T + 1), g i * linkDefect h φ a i) =
      ∑ i, g i * linkDefect h φ a i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hf : T + 1 ≤ ‖grid 1 i‖ := le_of_not_gt (mt mem_gridBall.mpr hi)
    have hv := mul_le_mul_of_nonneg_left hf hh.le
    unfold T at hv
    rw [mul_add, mul_add, mul_div_cancel₀ _ hh.ne'] at hv
    rw [linkDefect_zero hh hL hs a i (by rw [norm_grid_rescale, abs_of_pos hh]; linarith), mul_zero]
  change |∑ i, g i * linkDefect h φ a i| ≤ _
  rw [← hu]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ gridBall k 1 (T + 1), |g i| * (M * h ^ 3 / 24) := by
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (linkDefect_bound hh hL hs hφ hM _ _) (abs_nonneg _)
    _ ≤ 3 * T * (M * h ^ 3 / 24) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by unfold T; field_simp; ring

theorem sampledLink_gauss_defect (hh : 0 < h) (hr : 0 ≤ R) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ)
    (hm : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M) :
    |(∑ a, sampledLink k h a (-along (axes a) φ)) - (φ 0 - gridMean k h φ)| ≤
      3 * (R + 32 * h) * M / 8 * h ^ 2 := by
  rw [abs_sub_comm, ← gridPair_eq k hh, sampledLink_defect k hh]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ sampledLink_axis_error hh hr hL hs hφ hm hM a).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

theorem sampledLink_gauss_rate (hh : 0 < h) (hh₁ : h ≤ 1) (hr : 0 ≤ R)
    (hL : R ≤ (↑(k / 2) : ℝ) * h) (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ)
    (hm : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ 3 φ x‖ ≤ M)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    |(∑ a, sampledLink k h a (-along (axes a) φ)) - φ 0| ≤
      3 * (R + 32 * h) * M / 8 * h ^ 2 + (2 * R + 3) ^ 3 * C / (width k * h) ^ 3 := by
  have he := sampledLink_gauss_defect hh hr hL hs hφ hm hM
  have hu : |φ 0 - gridMean k h φ - φ 0| ≤ (2 * R + 3) ^ 3 * C / (width k * h) ^ 3 := by
    rw [sub_right_comm, sub_self, zero_sub, abs_neg]
    exact grid_mean_bound k hh hh₁ hr hs ((norm_nonneg _).trans (hC 0)) hC
  exact (abs_sub_le _ _ _).trans (add_le_add he hu)

end SeedCore.V5.B8Delta
