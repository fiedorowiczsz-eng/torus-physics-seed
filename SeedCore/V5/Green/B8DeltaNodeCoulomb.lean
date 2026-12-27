import SeedCore.V5.Green.B8DeltaNodeRate
import SeedCore.V5.Green.B8DeltaTorusExpansion

/-!
Quantitative free-space Coulomb asymptotics of the actual SEED inverse.
All constants are independent of the direction and the period. The
finite-volume constant and quadratic terms have their continuum values.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Real

namespace SeedCore.V5.B8Delta

theorem scaledGreen_coulomb_bound :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ i : Cube k,
      |scaledGreen h i - green (grid h i)| ≤
        C * h ^ 2 / (‖grid h i‖ + h) ^ 3 + B / (((k : ℝ) + 1) * h) := by
  obtain ⟨C, hc, hC⟩ := scaledGreen_node_rate
  obtain ⟨B, hb, hB⟩ := physicalKernel_model_bound
  refine ⟨C, B, hc, hb, ?_⟩
  intro k h hh i
  exact (abs_sub_le _ _ _).trans (add_le_add (hC k h hh i)
    (hB _ (by positivity) _ (grid_in_closed_period hh rfl i)))

/-- In lattice units the first, direction-uniform, correction is
bounded by a constant times the inverse cube of the distance. -/
theorem pointGreen_coulomb_bound :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ k : ℕ, ∀ i : Cube k,
      |pointGreen k i - 1 / (4 * π * ‖grid 1 i‖)| ≤
        C / (‖grid 1 i‖ + 1) ^ 3 + B / ((k : ℝ) + 1) := by
  obtain ⟨C, B, hc, hb, hu⟩ := scaledGreen_coulomb_bound
  refine ⟨C, B, hc, hb, ?_⟩
  intro k i
  simpa only [scaledGreen, div_one, green, one_pow, mul_one] using hu k 1 one_pos i

theorem lapGreen_coulomb_bound :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ p q : Cube k,
      let r := ‖grid h (displacement p q)‖
      |lapGreen (n := side k) (neutralPoint p) q / h - 1 / (4 * π * r)| ≤
        C * h ^ 2 / (r + h) ^ 3 + B / (((k : ℝ) + 1) * h) := by
  obtain ⟨C, B, hc, hb, hu⟩ := scaledGreen_coulomb_bound
  refine ⟨C, B, hc, hb, ?_⟩
  intro k h hh p q
  simpa only [scaledGreen, pointGreen_displacement, green] using hu k h hh (displacement p q)

theorem scaledGreen_volume_expansion :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ i : Cube k,
      let L := ((k : ℝ) + 1) * h
      let r := ‖grid h i‖
      0 < r → r < L / 8 →
      |scaledGreen h i - green (grid h i) - robinConstant / L - r ^ 2 / (6 * L ^ 3)| ≤
        C * h ^ 2 / (r + h) ^ 3 + B * r ^ 4 / L ^ 5 := by
  obtain ⟨C, hc, hC⟩ := scaledGreen_node_rate
  obtain ⟨B, hb, hB⟩ := torusGreen_volume_expansion
  refine ⟨C, B, hc, hb, ?_⟩
  intro k h hh i L r hr hx
  have hp : 0 < L := by unfold L; positivity
  have hn := norm_pos_iff.mp hr
  have hi : grid h i ∈ periodInterior L := mem_period_window (A := 2) le_rfl (by
    change 2 * r < L
    linarith)
  have he := hC k h hh i
  rw [physicalKernel_eq hp hi hn] at he
  have hu := hB L hp (grid h i) hx hn
  rw [abs_le] at he hu ⊢
  unfold siteRadius at he
  unfold r
  constructor <;> linarith

theorem lapGreen_coulomb_expansion :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ p q : Cube k,
      let L := ((k : ℝ) + 1) * h
      let r := ‖grid h (displacement p q)‖
      0 < r → r < L / 8 →
      |lapGreen (n := side k) (neutralPoint p) q / h - 1 / (4 * π * r) -
        robinConstant / L - r ^ 2 / (6 * L ^ 3)| ≤
        C * h ^ 2 / (r + h) ^ 3 + B * r ^ 4 / L ^ 5 := by
  obtain ⟨C, B, hc, hb, hu⟩ := scaledGreen_volume_expansion
  refine ⟨C, B, hc, hb, ?_⟩
  intro k h hh p q
  simpa only [scaledGreen, pointGreen_displacement, green] using hu k h hh (displacement p q)

theorem dipole_interaction_expansion :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ Q : ℝ, ∀ p q : Cube k,
      let L := ((k : ℝ) + 1) * h
      let r := ‖grid h (displacement p q)‖
      0 < r → r < L / 8 →
      |dipoleEnergy (m := k) h Q p q - selfEnergy (m := k) h Q p - selfEnergy (m := k) h Q q +
        Q ^ 2 * (1 / (4 * π * r) + robinConstant / L + r ^ 2 / (6 * L ^ 3))| ≤
        Q ^ 2 * (C * h ^ 2 / (r + h) ^ 3 + B * r ^ 4 / L ^ 5) := by
  obtain ⟨C, B, hc, hb, hu⟩ := lapGreen_coulomb_expansion
  refine ⟨C, B, hc, hb, ?_⟩
  intro k h hh Q p q L r hr hx
  have he := mul_le_mul_of_nonneg_left (hu k h hh p q hr hx) (sq_nonneg Q)
  rw [dipole_interaction, chargeGreen]
  rw [← abs_of_nonneg (sq_nonneg Q), ← abs_mul, abs_of_nonneg (sq_nonneg Q)] at he
  refine le_trans (le_of_eq ?_) he
  rw [← abs_neg]
  congr 1
  unfold L r
  ring

end SeedCore.V5.B8Delta
