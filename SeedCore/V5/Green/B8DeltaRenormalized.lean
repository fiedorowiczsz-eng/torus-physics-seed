import SeedCore.V5.Green.B8DeltaInfinitePositive

/-!
Remove the two self energies of the infinite lattice at mesh h. This
normalization is independent of the period and of the source positions.
The Robin term cancels between the diagonal and the interaction.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

def renormalizedDipole {k : ℕ} (h Q : ℝ) (p q : Cube k) :=
  dipoleEnergy (m := k) h Q p q - Q ^ 2 * (infiniteGreen 0 / h)

theorem renormalizedDipole_eq {k : ℕ} (h Q : ℝ) (p q : Cube k) :
    renormalizedDipole h Q p q =
      Q ^ 2 * (finiteKernel k 0 / h - infiniteGreen 0 / h - scaledGreen h (displacement p q)) := by
  rw [renormalizedDipole, dipoleEnergy_eq]
  ring

theorem finiteKernel_self_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h →
      |finiteKernel k 0 / h - infiniteGreen 0 / h - robinConstant / (width k * h)| ≤
        D * h ^ 2 / (width k * h) ^ 3 := by
  obtain ⟨D, hd, hD⟩ := pointGreen_diagonal_expansion
  refine ⟨D, hd, ?_⟩
  intro k h hh
  have hp := width_pos k
  rw [finiteKernel, integerNode_zero, div_mul_eq_div_div, ← sub_div, ← sub_div, abs_div,
    abs_of_pos hh]
  exact (div_le_div_of_nonneg_right (hD k) hh.le).trans_eq (by field_simp)

theorem selfEnergy_expansion :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ Q : ℝ, ∀ p : Cube k,
      |selfEnergy (m := k) h Q p - Q ^ 2 / 2 * (infiniteGreen 0 / h + robinConstant / (width k * h))| ≤
        Q ^ 2 / 2 * (D * h ^ 2 / (width k * h) ^ 3) := by
  obtain ⟨D, hd, hD⟩ := finiteKernel_self_bound
  refine ⟨D, hd, ?_⟩
  intro k h hh Q p
  rw [selfEnergy, chargeGreen_diagonal_eq, ← mul_sub, ← sub_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ Q ^ 2 / 2)]
  exact mul_le_mul_of_nonneg_left (hD k h hh) (by positivity)

theorem renormalizedDipole_expansion :
    ∃ D C B : ℝ, 0 < D ∧ 0 ≤ C ∧ 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ Q : ℝ, ∀ p q : Cube k,
      let L := width k * h
      let r := ‖grid h (displacement p q)‖
      0 < r → r < L / 8 →
      |renormalizedDipole h Q p q + Q ^ 2 * (1 / (4 * π * r) + r ^ 2 / (6 * L ^ 3))| ≤
        Q ^ 2 * (D * h ^ 2 / L ^ 3 + (C * h ^ 2 / (r + h) ^ 3 + B * r ^ 4 / L ^ 5)) := by
  obtain ⟨D, hd, hD⟩ := finiteKernel_self_bound
  obtain ⟨C, B, hc, hb, hB⟩ := scaledGreen_volume_expansion
  refine ⟨D, C, B, hd, hc, hb, ?_⟩
  intro k h hh Q p q L r hr hx
  rw [renormalizedDipole_eq, ← mul_add, abs_mul, abs_of_nonneg (sq_nonneg Q)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Q)
  have he := hD k h hh
  have hu := hB k h hh (displacement p q) hr hx
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add he hu))
  congr 1
  unfold L r width green
  ring

end SeedCore.V5.B8Delta
