import SeedCore.V5.Green.B8DeltaSharpUpper
import SeedCore.V5.Green.B8DeltaSharpLower
import Mathlib.Analysis.Asymptotics.Theta

/-!
Sharp L² order in physical length units. Neither the constants nor the
criterion for convergence require the periods to stay bounded away from
zero or infinity.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter Asymptotics
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

theorem torusKernelError_sharp :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ,
      c * √(periodMesh L k) ≤ torusKernelError L k ∧
        torusKernelError L k ≤ C * √(periodMesh L k) := by
  obtain ⟨c, hc, hl⟩ := torusGridKernel_L2_lower
  obtain ⟨C, hC, hu⟩ := torusGridKernel_L2_upper
  refine ⟨√c, √C, by positivity, by positivity, ?_⟩
  intro L hL k
  rw [← Real.sqrt_mul hc.le, ← Real.sqrt_mul hC.le]
  exact ⟨Real.sqrt_le_sqrt (hl L hL k), Real.sqrt_le_sqrt (hu L hL k)⟩

theorem torusGridKernel_dist_sharp :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      let d := dist ((memLp_torusGridKernel_all hL k 2).toLp (torusGridKernel L k))
        ((memLp_torusGreen hL (p := 2) two_ne_zero ENNReal.ofNat_ne_top
          (by norm_num)).toLp (torusGreen L))
      c * √(periodMesh L k) ≤ d ∧ d ≤ C * √(periodMesh L k) := by
  obtain ⟨c, C, hc, hC, hu⟩ := torusKernelError_sharp
  refine ⟨c, C, hc, hC, ?_⟩
  intro L hL k
  simpa only [torusKernelError_eq_dist hL] using hu L hL k

variable {α : Type*} {l : Filter α} {L : α → ℝ} {k : α → ℕ}

theorem torusKernelError_isTheta (hL : ∀ᶠ j in l, 0 < L j) (k : α → ℕ) :
    (fun j ↦ torusKernelError (L j) (k j)) =Θ[l] (fun j ↦ √(periodMesh (L j) (k j))) := by
  obtain ⟨c, C, hc, _, hu⟩ := torusKernelError_sharp
  constructor
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hL] with j hj
    simpa only [Real.norm_eq_abs, torusKernelError, abs_of_nonneg (Real.sqrt_nonneg _)] using
      (hu (L j) hj (k j)).2
  · refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [hL] with j hj
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (show 0 ≤ torusKernelError _ _ from Real.sqrt_nonneg _), le_inv_mul_iff₀ hc]
    exact (hu (L j) hj (k j)).1

theorem torusKernelError_tendsto_iff (hL : ∀ᶠ j in l, 0 < L j) :
    Tendsto (fun j ↦ torusKernelError (L j) (k j)) l (𝓝 0) ↔
      Tendsto (fun j ↦ periodMesh (L j) (k j)) l (𝓝 0) := by
  rw [(torusKernelError_isTheta hL k).tendsto_zero_iff]
  constructor
  · intro ht
    have hu := ht.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hu
    refine hu.congr' ?_
    filter_upwards [hL] with j hj
    exact Real.sq_sqrt (periodMesh_pos hj (k j)).le
  · intro ht
    simpa only [Real.sqrt_zero] using ht.sqrt

theorem torusKernelError_fixed_isTheta {P : ℝ} (hP : 0 < P) :
    torusKernelError P =Θ[atTop] (fun n ↦ √(periodMesh P n)) :=
  torusKernelError_isTheta (L := fun _ ↦ P) (Eventually.of_forall fun _ ↦ hP) id

end SeedCore.V5.B8Delta
