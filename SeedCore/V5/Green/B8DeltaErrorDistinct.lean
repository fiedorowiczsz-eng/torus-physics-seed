import SeedCore.V5.Green.B8DeltaPlacementIntegral

/-!
The two limiting L² coefficients are strictly ordered. This phenomenon
comes from where the piecewise constant interpolation places the
sample in each cell. It does not assert an intrinsic parity effect for
the discrete inverse at its nodes.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

def cornerShift := halfAxis 0 + halfAxis 1 + halfAxis 2

theorem cornerShift_apply (a : Fin 3) : cornerShift a = 1 / 2 := by
  fin_cases a <;> simp [cornerShift, halfAxis, axes]

theorem paritySite_corner (x : R3) :
    paritySite 1 (x - cornerShift) = paritySite 0 x := by
  funext a
  rw [paritySite_centered, paritySite, PiLp.sub_apply, cornerShift_apply,
    show parityShift 1 = 1 by norm_num [parityShift], show x a - 1 / 2 + 1 = x a + 1 / 2 by ring]

theorem shiftedLoss_corner (x : R3) :
    shiftedLoss cornerShift x = ‖infiniteError 1 (x - cornerShift)‖ ^ 2 := by
  rw [shiftedLoss, infiniteError, paritySite_corner, centeredSample]

theorem shiftedLoss_corner_integrable : Integrable (shiftedLoss cornerShift) volume := by
  have he : Integrable (fun x ↦ ‖infiniteError 1 x‖ ^ 2) volume :=
    (infiniteError_memLp 1).norm.integrable_sq
  have ht := (measurePreserving_add_right volume (-cornerShift)).integrable_comp_of_integrable he
  refine ht.congr (Eventually.of_forall fun x ↦ ?_)
  rw [Function.comp_apply, ← sub_eq_add_neg, shiftedLoss_corner]

theorem shiftedLoss_center_integral :
    (∫ x, shiftedLoss 0 x) = errorCoefficient 0 ^ 2 := by
  rw [errorCoefficient, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]
  simp only [shiftedLoss, centeredSample, sub_zero, infiniteError]

theorem shiftedLoss_corner_integral :
    (∫ x, shiftedLoss cornerShift x) = errorCoefficient 1 ^ 2 := by
  rw [errorCoefficient, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]
  simp only [shiftedLoss_corner]
  exact integral_sub_right_eq_self (fun x ↦ ‖infiniteError 1 x‖ ^ 2) cornerShift

theorem errorCoefficient_strict : errorCoefficient 0 < errorCoefficient 1 := by
  obtain ⟨h₂, he₂⟩ := shiftedLoss_step
    (by simp [halfAxis, axes] : (halfAxis 0 + halfAxis 1) 2 = 0) shiftedLoss_corner_integrable
  obtain ⟨h₁, he₁⟩ := shiftedLoss_step
    (by simp [halfAxis, axes] : halfAxis 0 1 = 0) h₂
  have hu : Integrable (shiftedLoss (0 + halfAxis 0)) volume := by rwa [zero_add]
  have he₀ := (shiftedLoss_step (rfl : (0 : R3) 0 = 0) hu).2
  rw [zero_add] at he₀
  apply (sq_lt_sq₀ (errorCoefficient_pos 0).le (errorCoefficient_pos 1).le).mp
  rw [← shiftedLoss_center_integral, ← shiftedLoss_corner_integral]
  exact (he₀.trans he₁).trans he₂

theorem torusKernelError_no_single_coefficient {L : ℕ → ℝ} (hL : ∀ᶠ k in atTop, 0 < L k)
    (c : ℝ) :
    ¬ Tendsto (fun k ↦ torusKernelError (L k) k / √(periodMesh (L k) k)) atTop (𝓝 c) := by
  intro hc
  have he (d : Fin 2) : errorCoefficient d = c := by
    have ht := parityIndex_tendsto d
    exact tendsto_nhds_unique
      (torusKernelError_parity_limit (L := L ∘ parityIndex d) d tendsto_id (ht.eventually hL))
      (hc.comp ht)
  exact errorCoefficient_strict.ne ((he 0).trans (he 1).symm)

end SeedCore.V5.B8Delta
