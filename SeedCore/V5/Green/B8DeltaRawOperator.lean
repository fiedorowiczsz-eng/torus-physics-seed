import SeedCore.V5.Green.B8DeltaTwoGridOperator
import SeedCore.V5.Green.B8DeltaErrorExtrema

/-!
The continuous response formed with the unmodified piecewise constant
kernel is a distinct operator from the sampled finite solve. Its exact
L² to uniform error is the full interpolation error, including the
dependence of its leading coefficient on the parity of the width.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter
open scoped BoundedContinuousFunction Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ}

def rawKernelResponse (hL : 0 < L) (k : ℕ) :=
  periodResponse hL (periodPair (memLp_torusGridKernel_all hL k 2))

theorem rawKernelResponse_exact_error (hL : 0 < L) (k : ℕ) :
    ‖rawKernelResponse hL k - torusInverseL2 hL‖ = torusKernelError L k :=
  (periodResponse_kernel_error hL (memLp_torusGridKernel_all hL k 2)
    (memLp_torusGreen_two hL)).trans (torusKernelError_eq_dist hL k).symm

theorem rawKernelResponse_sharp :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      c * √(periodMesh L k) ≤ ‖rawKernelResponse hL k - torusInverseL2 hL‖ ∧
        ‖rawKernelResponse hL k - torusInverseL2 hL‖ ≤ C * √(periodMesh L k) := by
  obtain ⟨c, C, hc, hC, hu⟩ := torusKernelError_sharp
  refine ⟨c, C, hc, hC, ?_⟩
  intro L hL k
  rw [rawKernelResponse_exact_error]
  exact hu L hL k

theorem rawKernelResponse_extrema (hL : 0 < L) :
    let ratio := fun k ↦ ‖rawKernelResponse hL k - torusInverseL2 hL‖ / √(periodMesh L k)
    liminf ratio atTop = errorCoefficient 0 ∧ limsup ratio atTop = errorCoefficient 1 := by
  simp only [rawKernelResponse_exact_error]
  exact torusKernelError_extrema (L := fun _ ↦ L) (Eventually.of_forall fun _ ↦ hL)

theorem rawKernelResponse_not_second_order (hL : 0 < L) :
    ¬ (fun k ↦ ‖rawKernelResponse hL k - torusInverseL2 hL‖) =O[atTop]
      (fun k ↦ periodMesh L k ^ 2) := by
  simp only [rawKernelResponse_exact_error]
  exact torusKernelError_not_second_order hL

end SeedCore.V5.B8Delta
