import SeedCore.V5.Green.B8DeltaElectric
import SeedCore.V5.Green.B8DeltaEdgeTaylor
import SeedCore.V5.Green.B8DeltaFreeStencil

/-!
Comparison of the continuum potential drop with the electric field at
the midpoint. Restriction to an annulus and dilation keep the constants
independent of the distance and orientation of the observation point.
-/

set_option autoImplicit false

noncomputable section

open Real Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem greenBand_along_unit {x : R3} (hx : ‖x‖ = 1) (a : Fin 3) :
    fderiv ℝ greenBand x (axes a) = -coulombField x a := by
  have he : greenBand =ᶠ[𝓝 x] green := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (show 1 / 4 < ‖x‖ by linarith)),
      continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖x‖ < 2 by linarith))]
      with y hy hy'
    exact greenBand_eq (le_of_lt hy) (le_of_lt hy')
  rw [he.fderiv_eq, coulombField_eq_along (norm_ne_zero_iff.mp (by linarith)), neg_neg, along]

theorem electric_unit_edge :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : R3, ‖x‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ a : Fin 3,
      |green (x - t • axes a) - green (x + t • axes a) - 2 * t * coulombField x a| ≤ B * t ^ 3 := by
  have hc : HasCompactSupport (iteratedFDeriv ℝ 3 greenBand) := greenBand_compact.iteratedFDeriv 3
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous
    (greenBand_contDiff.continuous_iteratedFDeriv (by norm_num))
  have hm := (norm_nonneg _).trans (hM 0)
  refine ⟨M / 3, by positivity, ?_⟩
  intro x hx t ht hs a
  have he (y : R3) (hy : ‖y - x‖ = t) : greenBand y = green y := by
    have hu := abs_le.mp ((abs_norm_sub_norm_le y x).trans_eq hy)
    exact greenBand_eq (by linarith) (by linarith)
  have hn : ‖t • axes a‖ = t := by
    rw [norm_smul, axes.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hu := edge_taylor_axis greenBand_contDiff hM ht x (axes a) (axes.orthonormal.norm_eq_one a)
  rw [he _ (by rw [sub_right_comm, sub_self, zero_sub, norm_neg, hn]),
    he _ (by rw [add_sub_cancel_left, hn]), greenBand_along_unit hx, mul_neg,
    ← sub_eq_add_neg] at hu
  exact hu.trans_eq (by ring)

theorem electric_centered_edge :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : R3, 1 ≤ ‖x‖ → ∀ a : Fin 3,
      |green (x - (1 / 2 : ℝ) • axes a) - green (x + (1 / 2 : ℝ) • axes a) - coulombField x a| ≤
        B / ‖x‖ ^ 4 := by
  obtain ⟨C, hc, hC⟩ := electric_unit_edge
  refine ⟨C / 8, by positivity, ?_⟩
  intro x hx a
  let R := ‖x‖
  have hp : 0 < R := by unfold R; linarith
  have hu : ‖R⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  have ht := hC _ hu (R⁻¹ * (1 / 2)) (by positivity)
    (mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ hx)) a
  have he (y : R3) : green (R⁻¹ • y) = R * green y := by
    rw [green_dilation (inv_pos.mpr hp), div_inv_eq_mul, mul_comm]
  have hf : 2 * (R⁻¹ * (1 / 2)) * coulombField (R⁻¹ • x) a = R * coulombField x a := by
    rw [coulombField_dilation (inv_pos.mpr hp)]
    field_simp
  rw [hf, ← smul_smul, ← smul_sub, ← smul_add, he, he,
    ← mul_sub, ← mul_sub, abs_mul, abs_of_pos hp] at ht
  apply (mul_le_mul_iff_right₀ hp).mp
  refine ht.trans_eq ?_
  change C * (R⁻¹ * (1 / 2)) ^ 3 = R * (C / 8 / R ^ 4)
  field_simp
  norm_num

end SeedCore.V5.B8Delta
