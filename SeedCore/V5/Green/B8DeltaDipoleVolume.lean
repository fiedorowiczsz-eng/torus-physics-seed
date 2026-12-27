import SeedCore.V5.Green.B8DeltaIntegerQuartic
import SeedCore.V5.Green.B8DeltaRenormalized

/-!
Comparison at the same physical spacing, independent of how fast that
spacing varies. Both self terms of the infinite-lattice energy use the
same value at the source. Its off-diagonal term uses the centered
representative of the periodic displacement.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

def infiniteDipole (h Q : ℝ) (m : Z3) :=
  Q ^ 2 / h * (infiniteGreen 0 - infiniteGreen m)

def dipoleOffset {k : ℕ} (p q : Cube k) := integerOffset (displacement p q)

def separation {k : ℕ} (h : ℝ) (p q : Cube k) := ‖grid h (displacement p q)‖

theorem separation_eq {k : ℕ} {h : ℝ} (hh : 0 < h) (p q : Cube k) :
    separation h p q = h * ‖integerPoint (dipoleOffset p q)‖ := by
  rw [separation, norm_grid_rescale, abs_of_pos hh, dipoleOffset, integerPoint_offset]

theorem dipoleEnergy_offset {k : ℕ} (h Q : ℝ) (p q : Cube k) :
    dipoleEnergy (m := k) h Q p q =
      Q ^ 2 / h * (finiteKernel k 0 - finiteKernel k (dipoleOffset p q)) := by
  have he : finiteKernel k (dipoleOffset p q) = pointGreen k (displacement p q) := by
    rw [finiteKernel, dipoleOffset, integerNode_offset]
  rw [dipoleEnergy_eq, scaledGreen, he]
  ring

theorem dipoleEnergy_volume_expansion :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ Q : ℝ, ∀ p q : Cube k,
      let L := width k * h
      let r := separation h p q
      r < L / 8 →
      |dipoleEnergy (m := k) h Q p q - infiniteDipole h Q (dipoleOffset p q) +
        Q ^ 2 * r ^ 2 / (6 * L ^ 3)| ≤ Q ^ 2 * B * r ^ 4 / L ^ 5 := by
  obtain ⟨B, hb, hB⟩ := finiteKernel_drop_expansion
  refine ⟨B, hb, ?_⟩
  intro k h hh Q p q L r hr
  have hp := width_pos k
  have he : r = h * ‖integerPoint (dipoleOffset p q)‖ := separation_eq hh p q
  have hn : ‖integerPoint (dipoleOffset p q)‖ < width k / 8 := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    rw [← he, ← mul_div_assoc, mul_comm h]
    exact hr
  have ht := mul_le_mul_of_nonneg_left (hB k (dipoleOffset p q) hn)
    (by positivity : 0 ≤ Q ^ 2 / h)
  rw [← abs_of_nonneg (by positivity : 0 ≤ Q ^ 2 / h), ← abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ Q ^ 2 / h)] at ht
  rw [dipoleEnergy_offset, infiniteDipole, he]
  unfold L
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · congr 1
    field_simp
  · field_simp

theorem infiniteGreen_scaled_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ p q : Cube k,
      let r := separation h p q
      |infiniteGreen (dipoleOffset p q) / h - 1 / (4 * π * r)| ≤ C * h ^ 2 / (r + h) ^ 3 := by
  obtain ⟨C, hc, hC⟩ := infiniteGreen_coulomb_bound
  refine ⟨C, hc, ?_⟩
  intro k h hh p q r
  have he : r = h * ‖integerPoint (dipoleOffset p q)‖ := separation_eq hh p q
  rw [he, show 4 * π * (h * ‖integerPoint (dipoleOffset p q)‖) = 4 * π * ‖integerPoint (dipoleOffset p q)‖ * h
    by ring, ← div_div, ← sub_div, abs_div, abs_of_pos hh]
  refine (div_le_div_of_nonneg_right (hC (dipoleOffset p q)) hh.le).trans_eq ?_
  rw [show h * ‖integerPoint (dipoleOffset p q)‖ + h = h * (‖integerPoint (dipoleOffset p q)‖ + 1) by ring]
  field_simp

theorem renormalizedDipole_sharp_bound :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ Q : ℝ, ∀ p q : Cube k,
      let L := width k * h
      let r := separation h p q
      0 < r → r < L / 8 →
      |renormalizedDipole h Q p q + Q ^ 2 * (1 / (4 * π * r) + r ^ 2 / (6 * L ^ 3))| ≤
        Q ^ 2 * (C * h ^ 2 / (r + h) ^ 3 + B * r ^ 4 / L ^ 5) := by
  obtain ⟨C, hc, hC⟩ := infiniteGreen_scaled_bound
  obtain ⟨B, hb, hB⟩ := dipoleEnergy_volume_expansion
  refine ⟨C, B, hc, hb, ?_⟩
  intro k h hh Q p q L r _ hx
  have he := mul_le_mul_of_nonneg_left (hC k h hh p q) (sq_nonneg Q)
  rw [← abs_of_nonneg (sq_nonneg Q), ← abs_mul, abs_of_nonneg (sq_nonneg Q)] at he
  have ht := (abs_sub _ _).trans (add_le_add (hB k h hh Q p q hx) he)
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · congr 1
    unfold renormalizedDipole infiniteDipole L r
    ring
  · unfold L r
    ring

end SeedCore.V5.B8Delta
