import SeedCore.V5.Green.B8DeltaIntegerLap

/-!
The leading finite-volume term can be removed everywhere on a
centered lattice cube, including at the source. Its residual source is
of order N⁻⁵. In a comparison of two cubes the singularities cancel.
-/

set_option autoImplicit false

noncomputable section

open InnerProductSpace Laplacian

namespace SeedCore.V5.B8Delta

def width (k : ℕ) : ℝ := (k : ℝ) + 1

def smoothVolume (N : ℝ) (x : R3) := N⁻¹ * unitRegular (N⁻¹ • x)

def finiteRemainder (k : ℕ) : Z3 → ℝ :=
  finiteKernel k - smoothVolume (width k) ∘ integerPoint

variable {k : ℕ} {m : Z3} {N : ℝ}

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem width_mono : Monotone width := by
  intro i j hij
  unfold width
  gcongr

theorem finiteRemainder_near :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ m : Z3, ‖integerPoint m‖ < width k / 2 →
      |finiteRemainder k m - green (integerPoint m)| ≤ B / (‖integerPoint m‖ + 1) ^ 3 := by
  obtain ⟨B, hb, hB⟩ := pointGreen_node_rate
  refine ⟨B, hb, ?_⟩
  intro k m hm
  have hh := width_pos k
  have he : physicalKernel (width k) (integerPoint m) = nodeModel k (integerNode k m) := by
    have hu := physicalKernel_node one_pos (integerNode k m)
    rw [mul_one, grid_integerNode hm, div_one] at hu
    exact hu
  have hp (a : Fin 3) : |integerPoint m a| < 3 * width k / 4 := by
    have ha := PiLp.norm_apply_le (integerPoint m) a
    rw [Real.norm_eq_abs] at ha
    linarith
  rw [physicalKernel_formula hh hp] at he
  have hu := hB k (integerNode k m)
  rw [grid_integerNode hm, ← he, add_comm, ← sub_sub] at hu
  exact hu

theorem freeStencil_smoothVolume (N : ℝ) (x : R3) :
    freeStencil 1 (smoothVolume N) x =
      N⁻¹ * freeStencil N⁻¹ unitRegular (N⁻¹ • x) := by
  rw [freeStencil, freeStencil, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [smoothVolume, one_smul, smul_add, smul_sub]
    ring

theorem smoothVolume_residual :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ x : R3, ‖x‖ < N / 2 →
      |freeStencil 1 (smoothVolume N) x + 1 / N ^ 3| ≤ C / N ^ 5 := by
  obtain ⟨M, hm, hM⟩ := fourth_derivative_bound unitRegular_contDiff unitRegular_compact
  refine ⟨M / 4 + 1, by positivity, ?_⟩
  intro N hN x hx
  have hi : ∀ a, |(N⁻¹ • x) a| < 3 / 4 := by
    intro a
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hN), inv_mul_lt_iff₀ hN]
    have hu := PiLp.norm_apply_le x a
    rw [Real.norm_eq_abs] at hu
    linarith
  have he := freeStencil_taylor (inv_pos.mpr hN) unitRegular_contDiff hM (N⁻¹ • x)
  rw [unitRegular_laplacian hi, mul_one] at he
  rw [freeStencil_smoothVolume, show 1 / N ^ 3 = N⁻¹ * (N⁻¹) ^ 2 by ring, ← mul_add,
    abs_mul, abs_of_pos (inv_pos.mpr hN)]
  refine (mul_le_mul_of_nonneg_left he (inv_pos.mpr hN).le).trans ?_
  rw [show N⁻¹ * (M * N⁻¹ ^ 4 / 4) = M / 4 / N ^ 5 by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem finiteRemainder_lap :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ m : Z3, ‖integerPoint m‖ < width k / 2 →
      |integerLap (finiteRemainder k) m - integerSource m| ≤ C / width k ^ 5 := by
  obtain ⟨C, hc, hC⟩ := smoothVolume_residual
  refine ⟨C, hc, ?_⟩
  intro k m hm
  rw [finiteRemainder, integerLap_sub, integerLap_finiteKernel hm, integerLap_comp_point]
  refine le_trans (le_of_eq ?_) (hC (width k) (width_pos k) (integerPoint m) hm)
  rw [← abs_neg]
  congr 1
  unfold width
  ring

end SeedCore.V5.B8Delta
