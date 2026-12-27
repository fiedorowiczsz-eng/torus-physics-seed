import SeedCore.V5.Green.B8DeltaAffineOscillation

/-!
Sharp L² to L∞ order for the same finite moment scheme. A single
unit datum per mesh gives a lower bound against every choice of grid
values in the affine reconstruction. The constants are independent
of both the side length and the number of grid sites.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter Asymptotics
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ}

theorem affineSup_recovery_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      ∃ z : periodL2 L, ‖z‖ = 1 ∧ ∀ b : Cube k → ℝ,
        c * √(periodMesh L k) ≤ ‖affineSupReconstruction hL k b - uniformInverse hL z‖ := by
  obtain ⟨A, hA, hu⟩ := kernelVector_midpoint_lower
  have ha : 0 < A := by linarith
  let c := √((1 / (4 * A)) / (128 * π)) / 4
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro L hL k
  let h := periodMesh L k
  have hh : 0 < h := periodMesh_pos hL k
  have hw : h ≤ L := by
    have he : ((k : ℝ) + 1) * h = L := periodMesh_width L k
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le]
  let v := (h / (4 * A)) • axes 0
  have hv : ‖v‖ = h / (4 * A) := by
    unfold v
    rw [norm_smul, axes.orthonormal.norm_eq_one, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_one]
  have hp : 0 < ‖v‖ := by rw [hv]; positivity
  have hs : 2 * A * ‖v‖ < L := by
    rw [hv, show 2 * A * (h / (4 * A)) = h / 2 by field_simp; norm_num]
    exact (half_lt_self hh).trans_le hw
  have ht : ‖v‖ < h / 2 := by
    rw [hv, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb := hu L hL v (norm_pos_iff.mp hp) hs
  obtain ⟨z, hz, he⟩ := torusInverseL2_midpoint_witness hL (centralTilePoint L k) v
    (lt_of_lt_of_le (by positivity) hb)
  refine ⟨z, hz, ?_⟩
  intro b
  have hg := centralTilePoint_bound hL k b z ht
  have heq : √(‖v‖ / (128 * π)) = 4 * (c * √h) := by
    rw [hv, show h / (4 * A) / (128 * π) = (1 / (4 * A) / (128 * π)) * h by ring,
      Real.sqrt_mul (by positivity)]
    unfold c
    ring
  change c * √h ≤ _
  linarith

theorem uniformMomentInverse_sharp :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      c * √(periodMesh L k) ≤ ‖uniformMomentInverse hL k - uniformInverse hL‖ ∧
        ‖uniformMomentInverse hL k - uniformInverse hL‖ ≤ C * √(periodMesh L k) := by
  obtain ⟨c, hc, hl⟩ := affineSup_recovery_lower
  obtain ⟨C, hC, hu⟩ := uniformMomentInverse_rate
  refine ⟨c, C, hc, hC, ?_⟩
  intro L hL k
  obtain ⟨z, hz, he⟩ := hl L hL k
  have ht := (uniformMomentInverse hL k - uniformInverse hL).le_opNorm z
  rw [hz, mul_one, sub_apply, uniformMomentInverse, ContinuousLinearMap.comp_apply] at ht
  exact ⟨(he _).trans ht, hu L hL k⟩

theorem uniformMomentInverse_isTheta (hL : 0 < L) :
    (fun k ↦ ‖uniformMomentInverse hL k - uniformInverse hL‖) =Θ[atTop]
      (fun k ↦ √(periodMesh L k)) := by
  obtain ⟨c, C, hc, _, hu⟩ := uniformMomentInverse_sharp
  constructor
  · refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun k ↦ ?_)
    rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (hu L hL k).2
  · refine Asymptotics.IsBigO.of_bound c⁻¹ (Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_norm, le_inv_mul_iff₀ hc]
    exact (hu L hL k).1

theorem uniformMomentInverse_not_first_order (hL : 0 < L) :
    ¬ (fun k ↦ ‖uniformMomentInverse hL k - uniformInverse hL‖) =O[atTop] periodMesh L :=
  fun he ↦ torusKernelError_not_first_order hL ((torusKernelError_fixed_isTheta hL).1.trans
    ((uniformMomentInverse_isTheta hL).2.trans he))

theorem uniformMomentInverse_not_second_order (hL : 0 < L) :
    ¬ (fun k ↦ ‖uniformMomentInverse hL k - uniformInverse hL‖) =O[atTop]
      (fun k ↦ periodMesh L k ^ 2) :=
  fun he ↦ torusKernelError_not_second_order hL ((torusKernelError_fixed_isTheta hL).1.trans
    ((uniformMomentInverse_isTheta hL).2.trans he))

end SeedCore.V5.B8Delta
