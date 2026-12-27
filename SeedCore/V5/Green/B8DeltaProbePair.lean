import SeedCore.V5.Green.B8DeltaProbeDefect
import SeedCore.V5.Green.B8DeltaProbeMass

/-!
Localized representation of an error in the positive graph Laplacian.
The near-pole defect is paired with an increment, while the smooth part
is controlled by a single shell average.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ}

def shellPair (h : ℝ) (u : Cube k → ℝ) :=
  (∑ i, u i * shellSource 1 (grid h i)) * h ^ 3

def probePair (h : ℝ) (u : Cube k → ℝ) :=
  (∑ i, probeDefect h i * (u i - u (center k))) * h

def localLapPair (h : ℝ) (u : Cube k → ℝ) :=
  (∑ i, localPole 1 (grid h i) * lap (n := side k) u i) * h

theorem probePair_eq (h : ℝ) (u : Cube k → ℝ) :
    probePair h u = localLapPair h u - shellPair h u +
      u (center k) * ((∑ i : Cube k, shellSource 1 (grid h i)) * h ^ 3) := by
  have he : (∑ i, localPole 1 (grid h i) * lap (n := side k) u i) =
      ∑ i, u i * gridLap h (localPole 1) i := lap_reciprocity (n := side k) _ _
  have hz : (∑ i : Cube k, gridLap h (localPole 1) i) = 0 :=
    SeedCore.L5_CoulombAndGreen.lap_sum_zero _
  rw [probePair, localLapPair, he, shellPair]
  have hu (i : Cube k) :
      probeDefect h i * (u i - u (center k)) =
        u i * gridLap h (localPole 1) i - h ^ 2 * (u i * shellSource 1 (grid h i)) +
        (h ^ 2 * u (center k)) * shellSource 1 (grid h i) -
        u (center k) * gridLap h (localPole 1) i := by
    unfold probeDefect
    ring
  simp only [hu, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz]
  ring

theorem probePair_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 / 32 →
      5 ≤ (↑(k / 2) : ℝ) * h → ∀ A : ℝ, 0 < A → ∀ u : Cube k → ℝ,
      (∀ i, ‖grid h i‖ < 24 → |u i| ≤ A ∧ |lap (n := side k) u i| ≤ A * h ^ 2) →
      |probePair h u| ≤ C * A * h := by
  obtain ⟨B, hb, hB⟩ := probeDefect_bound
  obtain ⟨D, hd, hD⟩ := local_oscillation
  refine ⟨B * D * (144 * π), by positivity, ?_⟩
  intro k h hh hs hk A ha u hu
  have hb' (i : Cube k) : |probeDefect h i * (u i - u (center k))| ≤ B * D * A * siteWeight h i := by
    by_cases hi : 3 ≤ ‖grid h i‖
    · rw [probeDefect_zero hh (by linarith) (by linarith) i hi, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (siteWeight_nonneg _ _)
    have hp := siteRadius_pos hh i
    have hc := (hD k h hh hs (by linarith) A ha u hu i (le_of_not_ge hi)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh.le) (by positivity))
    rw [abs_mul]
    refine (mul_le_mul (hB k h hh (by linarith) (by linarith) i) hc (abs_nonneg _)
      (by positivity)).trans_eq ?_
    change B * h ^ 4 / siteRadius h i ^ 5 * (D * A * siteRadius h i) =
      B * D * A * (h ^ 4 / siteRadius h i ^ 4)
    field_simp
  rw [probePair, abs_mul, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_right _ hh.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ ↦ hb' i)).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (siteWeight_sum hh k) (by positivity)).trans_eq (by ring)

theorem localLapPair_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ B : ℝ, 0 ≤ B → ∀ u : Cube k → ℝ,
      (∀ i, ‖grid h i‖ < 24 → |lap (n := side k) u i| ≤ B * h ^ 4) →
      |localLapPair h u| ≤ C * B * h ^ 2 := by
  obtain ⟨C, hc, hC⟩ := localPole_grid_mass
  refine ⟨C, hc, ?_⟩
  intro k h hh hs B hb u hu
  have he (i : Cube k) : |localPole 1 (grid h i) * lap (n := side k) u i| ≤
      |localPole 1 (grid h i)| * (B * h ^ 4) := by
    by_cases hi : ‖grid h i‖ < 24
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hu i hi) (abs_nonneg _)
    · rw [localPole_closed _ (by linarith), zero_mul, abs_zero, zero_mul]
  rw [localLapPair, abs_mul, abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ ↦ he i))) hh.le).trans ?_
  rw [← Finset.sum_mul]
  convert mul_le_mul_of_nonneg_right (hC k h hh hs) (by positivity : 0 ≤ B * h ^ 2) using 1 <;> ring

end SeedCore.V5.B8Delta
