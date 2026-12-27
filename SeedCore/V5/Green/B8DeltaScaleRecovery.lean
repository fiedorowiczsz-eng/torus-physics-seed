import SeedCore.V5.Green.B8DeltaTwoGrid
import Mathlib.Data.Nat.Log

/-!
Recover the regular part from its difference of scales. Halving the
argument at each step damps the truncation error by a factor four
when the last value is the estimate at the origin. Perturbations in
the data accumulate with a bounded geometric sum.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real

namespace SeedCore.V5.B8Delta

def recoverRegular (D : R3 → ℝ) (c : ℝ) : ℕ → R3 → ℝ
  | 0, _ => 2 * c
  | n + 1, x => D x + recoverRegular D c n ((2 : ℝ)⁻¹ • x) / 2

def recoveryDepth (k : ℕ) := Nat.clog 2 (k + 1)

theorem recoveryDepth_bound (k : ℕ) : width k ^ 2 ≤ (4 : ℝ) ^ recoveryDepth k := by
  have he : width k ≤ (2 : ℝ) ^ recoveryDepth k := by
    unfold width recoveryDepth
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (k + 1)
  have ht := pow_le_pow_left₀ (width_pos k).le he 2
  rwa [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at ht

theorem periodCell_half {x : R3} (hx : x ∈ periodCell 1) :
    (2 : ℝ)⁻¹ • x ∈ periodCell 1 := by
  refine mem_periodCell.mpr fun a ↦ ?_
  have hi := mem_periodCell.mp hx a
  rw [PiLp.smul_apply, smul_eq_mul]
  constructor <;> linarith

theorem recoverRegular_measurable {D : R3 → ℝ} (hd : Measurable D) (c : ℝ) (n : ℕ) :
    Measurable (recoverRegular D c n) := by
  induction n with
  | zero => simp only [show recoverRegular D c 0 = fun _ ↦ 2 * c from rfl]; exact measurable_const
  | succ n ih =>
    exact hd.add ((ih.comp (show Measurable (fun x : R3 ↦ (2 : ℝ)⁻¹ • x) by fun_prop)).div_const 2)

theorem recoverRegular_error {D : R3 → ℝ} {c B M : ℝ}
    (hd : ∀ x ∈ periodCell 1, |D x - scaleDifference x| ≤ B)
    (hc : |c - scaleDifference 0| ≤ B)
    (hM : ∀ x y, |unitRegular x - unitRegular y| ≤ M * ‖x - y‖)
    (n : ℕ) (x : R3) (hx : x ∈ periodCell 1) :
    |recoverRegular D c n x - unitRegular x| ≤ 2 * B + M * ‖x‖ / 4 ^ n := by
  induction n generalizing x with
  | zero =>
    have hv := hM 0 x
    rw [zero_sub, norm_neg] at hv
    rw [scaleDifference_eq, smul_zero, abs_le] at hc
    rw [recoverRegular, pow_zero, div_one, abs_le]
    rw [abs_le] at hv
    constructor <;> linarith
  | succ n ih =>
    have hi := ih _ (periodCell_half hx)
    have he := hd x hx
    rw [scaleDifference_eq, abs_le] at he
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), abs_le] at hi
    rw [recoverRegular, pow_succ,
      show M * ‖x‖ / (4 ^ n * 4) = M * ((2 : ℝ)⁻¹ * ‖x‖) / 4 ^ n / 2 by ring, abs_le]
    constructor <;> linarith

theorem scaleDifference_zero : 2 * scaleDifference 0 = robinConstant := by
  have he := smoothVolume_zero 0
  norm_num [smoothVolume, width] at he
  rw [scaleDifference_eq, smul_zero, he]
  ring

theorem robin_twoGrid_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ,
      |2 * width k * (finiteKernel k 0 - finiteKernel (twiceIndex k) 0) - robinConstant| ≤
        B * periodMesh 1 k ^ 2 := by
  obtain ⟨C, hc, hC⟩ := twoGridSample_rate
  refine ⟨2 * C, by positivity, ?_⟩
  intro k
  have he := hC k (center k)
  rw [grid_center, twoGridSample, integerOffset_center] at he
  rw [← scaleDifference_zero, mul_assoc 2, ← mul_sub, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2), mul_assoc]
  simp only [finiteKernel, integerNode_zero] at he ⊢
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end SeedCore.V5.B8Delta
