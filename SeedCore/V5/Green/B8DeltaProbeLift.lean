import SeedCore.V5.Green.B8DeltaProbePair

/-!
Second-order point accuracy follows from a first-order bound on a
neighborhood, a fourth-order residual before division by the squared
mesh, and second-order accuracy against one fixed smooth shell.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

theorem point_from_shell {B D : ℝ} (hb : 0 < B) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 / 32 →
      5 ≤ (↑(k / 2) : ℝ) * h → ∀ u : Cube k → ℝ,
      (∀ i, ‖grid h i‖ < 24 → |u i| ≤ B * h ∧ |lap (n := side k) u i| ≤ B * h ^ 4) →
      |shellPair h u| ≤ D * h ^ 2 → |u (center k)| ≤ C * h ^ 2 := by
  obtain ⟨P, hp, hP⟩ := probePair_bound
  obtain ⟨Q, hq, hQ⟩ := localLapPair_bound
  obtain ⟨S, hs, hS⟩ := shellSource_grid_mass
  refine ⟨Q * B + D + P * B + B * S, by positivity, ?_⟩
  intro k h hh hh' hk u hu hw
  have hh1 : h ≤ 1 := by linarith
  have h₁ := hP k h hh hh' hk (B * h) (by positivity) u (fun i hi ↦
    ⟨(hu i hi).1, (hu i hi).2.trans (by
      rw [show h ^ 4 = h * h * h ^ 2 by ring, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hh1) (sq_nonneg _))⟩)
  have h₂ := hQ k h hh hh1 B hb.le u (fun i hi ↦ (hu i hi).2)
  have h₃ := hS k h hh hh1 hk
  let m := (∑ i : Cube k, shellSource 1 (grid h i)) * h ^ 3
  have hc : |u (center k)| ≤ B :=
    (hu (center k) (by rw [grid_center, norm_zero]; norm_num)).1.trans
      (mul_le_of_le_one_right hb.le hh1)
  have h₄ : |u (center k) * (m + 1)| ≤ B * (S * h ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hc h₃ (abs_nonneg _) hb.le
  have he : u (center k) = localLapPair h u - shellPair h u - probePair h u +
      u (center k) * (m + 1) := by
    rw [probePair_eq]
    unfold m
    ring
  conv_lhs => rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₂ hw)) h₁))
    h₄).trans_eq ?_)
  ring

end SeedCore.V5.B8Delta
