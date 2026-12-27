import SeedCore.V5.Green.B8DeltaErrorLimit

/-!
Limit coefficients for both subsequences of the cell interpolation.
They are given by convergent integrals on Euclidean space and are
independent of the choice of a positive physical length at each stage.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

def errorCoefficient (d : Fin 2) := √(∫ x, ‖infiniteError d x‖ ^ 2)

theorem errorCoefficient_integrable (d : Fin 2) :
    Integrable (fun x ↦ ‖infiniteGreen (paritySite d x) - 1 / (4 * π * ‖x‖)‖ ^ 2) volume :=
  (infiniteError_memLp d).norm.integrable_sq

theorem errorCoefficient_norm (d : Fin 2) :
    ‖(infiniteError_memLp d).toLp (infiniteError d)‖ = errorCoefficient d := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (infiniteError_memLp d).aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, errorCoefficient, Real.sqrt_eq_rpow, one_div (2 : ℝ)]
  simp only [Real.rpow_two]

theorem unitError_norm (d : Fin 2) (n : ℕ) :
    ‖(unitError_memLp d n).toLp (unitError d n)‖ =
      torusKernelError (width (parityIndex d n)) (parityIndex d n) := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (unitError_memLp d n).aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, unitError, kernelErrorField_integral (width_pos _)]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

theorem torusKernelError_unit_limit (d : Fin 2) :
    Tendsto (fun n ↦ torusKernelError (width (parityIndex d n)) (parityIndex d n))
      atTop (𝓝 (errorCoefficient d)) := by
  simpa only [unitError_norm, errorCoefficient_norm] using (unitError_tendsto_L2 d).norm

theorem errorCoefficient_pos (d : Fin 2) : 0 < errorCoefficient d := by
  obtain ⟨c, _, hc, _, hC⟩ := torusKernelError_sharp
  refine hc.trans_le (ge_of_tendsto' (torusKernelError_unit_limit d) fun n ↦ ?_)
  simpa only [periodMesh_width_one, Real.sqrt_one, mul_one] using
    (hC _ (width_pos (parityIndex d n)) (parityIndex d n)).1

theorem torusKernelError_parity_limit {α : Type*} {l : Filter α} {n : α → ℕ} {L : α → ℝ}
    (d : Fin 2) (hn : Tendsto n l atTop) (hL : ∀ᶠ j in l, 0 < L j) :
    Tendsto (fun j ↦ torusKernelError (L j) (parityIndex d (n j)) /
      √(periodMesh (L j) (parityIndex d (n j)))) l (𝓝 (errorCoefficient d)) := by
  refine ((torusKernelError_unit_limit d).comp hn).congr' ?_
  filter_upwards [hL] with j hj
  exact (torusKernelError_mesh_ratio hj _).symm

theorem torusKernelError_fixed_parity {L : ℝ} (hL : 0 < L) (d : Fin 2) :
    Tendsto (fun n ↦ torusKernelError L (parityIndex d n) / √(periodMesh L (parityIndex d n)))
      atTop (𝓝 (√(∫ x, ‖infiniteGreen (paritySite d x) - 1 / (4 * π * ‖x‖)‖ ^ 2))) :=
  torusKernelError_parity_limit (L := fun _ ↦ L) d tendsto_id (Eventually.of_forall fun _ ↦ hL)

end SeedCore.V5.B8Delta
