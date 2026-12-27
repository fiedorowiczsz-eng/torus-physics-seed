import SeedCore.V5.Green.B8DeltaInfiniteVolume

/-!
Sample the regular part without knowing the continuum solution or the
infinite lattice. Subtraction on two finite cubes at the same lattice
displacement cancels the entire infinite lattice kernel, including its
diagonal value. The samples approximate a smooth difference of scales.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

def twiceIndex (k : ℕ) := 2 * k + 1

def twoGridSample (k : ℕ) (i : Cube k) :=
  width k * (pointGreen k i - finiteKernel (twiceIndex k) (integerOffset i))

def scaleDifference := unitRegular - smoothVolume 2

theorem width_twice (k : ℕ) : width (twiceIndex k) = 2 * width k := by
  unfold twiceIndex width
  push_cast
  ring

theorem scaleDifference_eq (x : R3) :
    scaleDifference x = unitRegular x - unitRegular ((2 : ℝ)⁻¹ • x) / 2 := by
  rw [scaleDifference, Pi.sub_apply, smoothVolume, inv_mul_eq_div]

theorem scaleDifference_contDiff : ContDiff ℝ 4 scaleDifference := by
  refine unitRegular_contDiff.sub ?_
  exact contDiff_const.mul (unitRegular_contDiff.comp (by fun_prop :
    ContDiff ℝ 4 (fun x : R3 ↦ (2 : ℝ)⁻¹ • x)))

theorem scaleDifference_compact : HasCompactSupport scaleDifference := by
  refine unitRegular_compact.sub ?_
  have he := unitRegular_compact.comp_smul (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
  exact he.mul_left (f := fun _ ↦ (2 : ℝ)⁻¹)

theorem integerOffset_inside_twice {k : ℕ} (i : Cube k) :
    ‖integerPoint (integerOffset i)‖ < width (twiceIndex k) / 2 := by
  have hp := width_pos k
  rw [integerPoint_offset, width_twice]
  have he : ‖grid 1 i‖ ^ 2 ≤ 3 * (width k / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _a : Fin 3, (width k / 2) ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (grid_in_closed_period one_pos (mul_one _) i a) 2
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith [sq_pos_of_pos hp]

theorem scaleDifference_grid {k : ℕ} (i : Cube k) :
    scaleDifference (grid (periodMesh 1 k) i) =
      width k * (smoothVolume (width k) (grid 1 i) -
        smoothVolume (width (twiceIndex k)) (grid 1 i)) := by
  have hp := width_pos k
  have he : grid (periodMesh 1 k) i = (width k)⁻¹ • grid 1 i := by
    ext a
    rw [grid_rescale, PiLp.smul_apply, smul_eq_mul, periodMesh, one_div, width]
  rw [scaleDifference_eq, he, smul_smul, smoothVolume, smoothVolume, width_twice,
    mul_inv]
  field_simp

theorem twoGridSample_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ i : Cube k,
      |twoGridSample k i - scaleDifference (grid (periodMesh 1 k) i)| ≤
        C * periodMesh 1 k ^ 2 := by
  obtain ⟨B, hb, hB⟩ := pointGreen_infinite_volume
  refine ⟨2 * B, by positivity, ?_⟩
  intro k i
  have hp := width_pos k
  have hi := integerOffset_node (integerOffset_inside_twice i)
  have he := hB (twiceIndex k) (integerNode (twiceIndex k) (integerOffset i))
  rw [← integerPoint_offset, hi, integerPoint_offset] at he
  have hv := (abs_sub _ _).trans (add_le_add (hB k i) he)
  rw [twoGridSample, scaleDifference_grid, ← mul_sub, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hv) hp.le).trans ?_
  · congr 1
    unfold finiteKernel
    abel
  · rw [width_twice, show periodMesh 1 k = 1 / width k from rfl]
    field_simp
    linarith

end SeedCore.V5.B8Delta
