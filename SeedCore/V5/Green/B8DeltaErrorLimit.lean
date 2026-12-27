import SeedCore.V5.Green.B8DeltaErrorParity

/-!
Strong convergence of the error viewed in lattice units on all of ℝ³.
The limiting function is the piecewise constant interpolation of the
infinite lattice Green function minus the Euclidean fundamental solution.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

theorem error_domination (d : Fin 2) :
    ∃ g : R3 → ℝ, Integrable g volume ∧ ∀ᵐ x ∂volume,
      (∀ n, ‖unitError d n x‖ ^ 2 ≤ g x) ∧ ‖infiniteError d x‖ ^ 2 ≤ g x := by
  obtain ⟨B, _, hB⟩ := unitError_domination
  refine ⟨fun x ↦ B * meshWeight 1 x, (integrable_meshWeight one_pos).const_mul _, ?_⟩
  filter_upwards [volume.ae_ne (0 : R3), ae_all_iff.mpr (hB d)] with x hx h
  exact ⟨h, le_of_tendsto' ((unitError_tendsto d hx).norm.pow 2) h⟩

theorem infiniteError_memLp (d : Fin 2) : MemLp (infiniteError d) 2 volume := by
  have hm : AEStronglyMeasurable (infiniteError d) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := unitError d)
      (fun n ↦ (unitError_memLp d n).aestronglyMeasurable)
      ((volume.ae_ne (0 : R3)).mono (fun _ hx ↦ unitError_tendsto d hx))
  obtain ⟨g, hi, hg⟩ := error_domination d
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine hi.mono' (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hg] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hx.2

theorem unitError_square_limit (d : Fin 2) :
    Tendsto (fun n ↦ ∫ x, ‖unitError d n x - infiniteError d x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨g, hi, hg⟩ := error_domination d
  let F := fun (n : ℕ) (x : R3) ↦ ‖unitError d n x - infiniteError d x‖ ^ 2
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (((unitError_memLp d n).aestronglyMeasurable.sub
      (infiniteError_memLp d).aestronglyMeasurable).norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ 4 * g x := by
    filter_upwards [hg] with x hx
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    nlinarith [hx.1 n, hx.2, sq_nonneg (‖unitError d n x‖ - ‖infiniteError d x‖)]
  have he := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ 4 * g x) hm (hi.const_mul 4) hb (by
      filter_upwards [volume.ae_ne (0 : R3)] with x hx
      have ht := ((unitError_tendsto d hx).sub_const (infiniteError d x)).norm.pow 2
      rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
      exact ht)
  rw [integral_zero] at he
  exact he

theorem unitError_tendsto_L2 (d : Fin 2) :
    Tendsto (fun n ↦ (unitError_memLp d n).toLp (unitError d n))
      atTop (𝓝 ((infiniteError_memLp d).toLp (infiniteError d))) := by
  refine tendsto_toLp_of_integral_power two_ne_zero ENNReal.ofNat_ne_top
    (unitError_memLp d) (infiniteError_memLp d) ?_
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two]
  exact unitError_square_limit d

end SeedCore.V5.B8Delta
