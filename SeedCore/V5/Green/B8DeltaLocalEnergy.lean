import SeedCore.V5.Green.B8DeltaPointScale

/-!
A discrete Caccioppoli estimate. Apply the positive graph Laplacian
to the square of a field and transfer the Laplacian onto a fixed
smooth cutoff. The energy estimate uses only nearby values of the
field and its Laplacian.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h A : ℝ}

theorem lap_square_edge (u : Cube k → ℝ) (i : Cube k) (a : Fin 3) :
    (electro (n := side k) u a i) ^ 2 ≤
      2 * u i * lap (n := side k) u i - lap (n := side k) (fun j ↦ u j ^ 2) i := by
  let d := fun b ↦ (u i - u (after (n := side k) b i)) ^ 2 +
    (u i - u (before (n := side k) b i)) ^ 2
  calc
    _ ≤ d a := by
      simp only [electro, d, neg_sq, ← neg_sub (u (after (n := side k) a i)) (u i)]
      nlinarith [sq_nonneg (u i - u (before (n := side k) a i))]
    _ ≤ ∑ b, d b := Finset.single_le_sum (f := d)
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ _)
    _ = _ := by
      rw [lap_centered, lap_centered, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by unfold d; ring

theorem compact_gridLap_support {φ : R3 → ℝ} {R : ℝ} (hh : 0 < h) (hs : h ≤ 1)
    (hk : R ≤ (↑(k / 2) : ℝ) * h) (hz : ∀ x, R ≤ ‖x‖ → φ x = 0)
    (i : Cube k) (hi : R + 1 ≤ ‖grid h i‖) : gridLap h φ i = 0 := by
  have he := stencilError_support hh hs hk hz i hi
  have hu : φ =ᶠ[nhds (grid h i)] (fun _ ↦ 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds
      (show R < ‖grid h i‖ by linarith))] with x hx
    exact hz x (le_of_lt hx)
  have hl := (InnerProductSpace.laplacian_congr_nhds hu).eq_of_nhds
  simpa [stencilError, hl] using he

theorem energy_cutoff_lap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → 4 ≤ (↑(k / 2) : ℝ) * h →
      ∀ i : Cube k, |gridLap h (cutoff 2) i| ≤ B * h ^ 2 := by
  obtain ⟨B, hb⟩ := ((cutoff_compact (by norm_num : (0 : ℝ) < 2)).iteratedFDeriv 2).exists_bound_of_continuous
    ((cutoff_smooth 2).continuous_iteratedFDeriv (by norm_num))
  have hB := (norm_nonneg _).trans (hb 0)
  refine ⟨3 * B, by positivity, ?_⟩
  intro k h hh hk i
  rw [gridLap_formula hh hk (fun _ hx ↦ cutoff_zero (by norm_num) (by linarith))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, B * h ^ 2 := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have he := symmetric_second_spatial (cutoff_smooth 2) hb (grid h i) (h • axes a)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, axes.orthonormal.norm_eq_one, mul_one] at he
      rw [← sub_add_eq_sub_sub, abs_sub_comm]
      exact he
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem local_energy_point {B : ℝ} (hh : 0 < h) (hs : h ≤ 1) (hk : 4 ≤ (↑(k / 2) : ℝ) * h)
    (hb : 0 ≤ B) (hB : ∀ i : Cube k, |gridLap h (cutoff 2) i| ≤ B * h ^ 2)
    (u : Cube k → ℝ) (ha : 0 < A)
    (hu : ∀ i, ‖grid h i‖ < 5 → |u i| ≤ A ∧ |lap (n := side k) u i| ≤ A * h ^ 2)
    (i : Cube k) :
    |cutoff 2 (grid h i) * (2 * u i * lap (n := side k) u i) -
      u i ^ 2 * gridLap h (cutoff 2) i| ≤ (2 + B) * A ^ 2 * h ^ 2 := by
  by_cases hi : ‖grid h i‖ < 5
  · have hc : |cutoff 2 (grid h i)| ≤ 1 :=
      abs_le.mpr ⟨(by linarith [show 0 ≤ cutoff 2 (grid h i) from unitCut.nonneg]),
        unitCut.le_one⟩
    obtain ⟨h₁, h₂⟩ := hu i hi
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    calc
      _ ≤ 1 * (2 * A * (A * h ^ 2)) + A ^ 2 * (B * h ^ 2) := by
        have := hB i
        gcongr
      _ = _ := by ring
  · rw [compact_gridLap_support hh hs hk (fun _ hx ↦ cutoff_zero (by norm_num) (by linarith))
        i (by linarith), cutoff_zero (by norm_num) (by linarith), zero_mul, mul_zero, sub_zero, abs_zero]
    positivity

end SeedCore.V5.B8Delta
