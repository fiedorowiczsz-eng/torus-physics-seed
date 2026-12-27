import SeedCore.V5.Green.B8DeltaScaleRecovery
import SeedCore.V5.Green.B8DeltaAffineGrid

/-!
A finite reconstruction of the physical kernel. The input consists
of two actual SEED point solves, with N and 2N sites per axis. The
free-space pole is added analytically. No values of an unknown smooth
remainder enter the construction.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real

namespace SeedCore.V5.B8Delta

def twoGridRegular (k : ℕ) :=
  recoverRegular (affineGrid k (twoGridSample k)) (twoGridSample k (center k)) (recoveryDepth k)

def twoGridKernel (L : ℝ) (k : ℕ) (x : R3) :=
  green x + L⁻¹ * twoGridRegular k (L⁻¹ • x)

theorem twoGridRegular_measurable (k : ℕ) : Measurable (twoGridRegular k) :=
  recoverRegular_measurable (affineGrid_measurable k _) _ _

theorem twoGridKernel_measurable (L : ℝ) (k : ℕ) : Measurable (twoGridKernel L k) := by
  refine (show Measurable green by unfold green; fun_prop).add (measurable_const.mul ?_)
  exact (twoGridRegular_measurable k).comp
    (show Measurable (fun x : R3 ↦ L⁻¹ • x) by fun_prop)

theorem twoGridRegular_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ x ∈ periodCell 1,
      |twoGridRegular k x - unitRegular x| ≤ B * periodMesh 1 k ^ 2 := by
  obtain ⟨C, hc, hC⟩ := twoGridSample_rate
  obtain ⟨A, ha, hA⟩ := unitRegular_lipschitz
  obtain ⟨M, _, hm, _, hM, _⟩ := compact_derivative_bounds
    scaleDifference_contDiff scaleDifference_compact
  let D := 13 * C + 5 * M
  have hd : 0 < D := by unfold D; positivity
  refine ⟨2 * D + A, by positivity, ?_⟩
  intro k x hx
  have h₀ : |twoGridSample k (center k) - scaleDifference 0| ≤ D * periodMesh 1 k ^ 2 := by
    have hu := hC k (center k)
    rw [grid_center] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith) (sq_nonneg _))
  have hi : |twoGridRegular k x - unitRegular x| ≤
      2 * (D * periodMesh 1 k ^ 2) + A * ‖x‖ / 4 ^ recoveryDepth k := by
    by_cases hk : k = 0
    · subst k
      have he : recoveryDepth 0 = 0 := by simp [recoveryDepth]
      rw [twoGridRegular, he]
      exact recoverRegular_error (D := scaleDifference)
        (fun _ _ ↦ by rw [sub_self, abs_zero]; positivity) h₀ hA 0 x hx
    · exact recoverRegular_error
        (fun _ hy ↦ affineGrid_rate (Nat.one_le_iff_ne_zero.mpr hk) scaleDifference_contDiff
          hM (hC k) hy) h₀ hA _ x hx
  have hx' := periodCell_subset_closedBall 1 hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx'
  refine hi.trans ?_
  rw [add_mul (2 * D) A, mul_assoc 2 D]
  refine add_le_add (le_refl (2 * (D * periodMesh 1 k ^ 2))) ?_
  have hp := width_pos k
  calc
    _ ≤ A * 1 / width k ^ 2 := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx' ha)
        (by positivity) (recoveryDepth_bound k)
    _ = _ := by rw [show periodMesh 1 k = 1 / width k from rfl]; ring

theorem periodCell_normalize {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ periodCell L) :
    L⁻¹ • x ∈ periodCell 1 := by
  refine mem_periodCell.mpr fun a ↦ ?_
  have hi := mem_periodCell.mp hx a
  rw [PiLp.smul_apply, smul_eq_mul, le_inv_mul_iff₀ hL, inv_mul_lt_iff₀ hL]
  constructor <;> linarith

theorem twoGridKernel_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, ∀ x ∈ periodCell L,
      |twoGridKernel L k x - physicalKernel L x| ≤ B * periodMesh L k ^ 2 / L ^ 3 := by
  obtain ⟨B, hb, hB⟩ := twoGridRegular_rate
  refine ⟨B, hb, ?_⟩
  intro L hL k x hx
  have hi (a : Fin 3) : |x a| < 3 * L / 4 := by
    have he := mem_periodCell.mp hx a
    rw [abs_lt]
    constructor <;> linarith
  rw [twoGridKernel, physicalKernel_formula hL hi, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_pos (inv_pos.mpr hL), periodMesh_unit L]
  refine (mul_le_mul_of_nonneg_left (hB k _ (periodCell_normalize hL hx))
    (inv_pos.mpr hL).le).trans_eq ?_
  field_simp

end SeedCore.V5.B8Delta
