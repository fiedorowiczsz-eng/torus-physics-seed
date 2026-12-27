import SeedCore.V5.Green.B8DeltaPeriodResponse

/-!
The response of the reconstructed kernel converges in operator norm
from volume L² into the uniform norm on the entire covering space. Its
limit agrees with the periodic Newton operator for continuous periodic
data. The corrected kernel and the raw finite inverse are distinct.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter
open scoped BoundedContinuousFunction Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {f g : R3 → ℝ}

def torusInverseL2 (hL : 0 < L) := periodResponse hL (periodPair (memLp_torusGreen_two hL))

def twoGridInverseL2 (hL : 0 < L) (k : ℕ) :=
  periodResponse hL (periodPair (memLp_twoGridKernel_two hL k))

theorem periodResponse_integral (hL : 0 < L)
    (hg : MemLp g 2 (volume.restrict (periodCell L)))
    (hf : MemLp f 2 (volume.restrict (periodCell L))) (x : R3) :
    IntegrableOn (fun y ↦ g y * f (wrap L (y + x))) (periodCell L) volume ∧
      periodResponse hL (periodPair hg) (hf.toLp f) x =
        ∫ y in periodCell L, g y * f (wrap L (y + x)) :=
  periodPair_integral hg (hf.comp_measurePreserving (periodMove_preserving hL x))

theorem torusInverseL2_periodic (hL : 0 < L) (u : periodL2 L) :
    cubePeriodic L (torusInverseL2 hL u) :=
  periodResponse_periodic hL _ u

theorem twoGridInverseL2_periodic (hL : 0 < L) (k : ℕ) (u : periodL2 L) :
    cubePeriodic L (twoGridInverseL2 hL k u) :=
  periodResponse_periodic hL _ u

theorem torusInverseL2_eq (hL : 0 < L) (hp : cubePeriodic L f) (hc : Continuous f)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    ⇑(torusInverseL2 hL (hf.toLp f)) = torusPotential L f := by
  funext x
  rw [torusInverseL2, (periodResponse_integral hL (memLp_torusGreen_two hL) hf x).2,
    torusPotential_formula hL hc]
  simp only [hp.wrap_eq]

theorem periodResponse_kernel_error (hL : 0 < L)
    (hg : MemLp g 2 (volume.restrict (periodCell L)))
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    ‖periodResponse hL (periodPair hg) - periodResponse hL (periodPair hf)‖ =
      dist (hg.toLp g) (hf.toLp f) := by
  have he := (periodResponse hL).isometry.dist_eq (periodPair hg) (periodPair hf)
  rw [dist_eq_norm] at he
  exact he.trans ((InnerProductSpace.toDualMap ℝ (periodL2 L)).isometry.dist_eq _ _)

theorem twoGridInverseL2_exact_error (hL : 0 < L) (k : ℕ) :
    ‖twoGridInverseL2 hL k - torusInverseL2 hL‖ =
      dist ((memLp_twoGridKernel_two hL k).toLp (twoGridKernel L k))
        ((memLp_torusGreen_two hL).toLp (torusGreen L)) :=
  periodResponse_kernel_error hL (memLp_twoGridKernel_two hL k) (memLp_torusGreen_two hL)

theorem twoGridInverseL2_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      ‖twoGridInverseL2 hL k - torusInverseL2 hL‖ ≤ B * periodMesh L k ^ 2 / √(L ^ 3) := by
  obtain ⟨B, hb, hB⟩ := twoGridKernel_L2_rate
  exact ⟨B, hb, fun L hL k ↦ (twoGridInverseL2_exact_error hL k).trans_le (hB L hL k)⟩

theorem twoGridInverseL2_tendsto (hL : 0 < L) :
    Tendsto (twoGridInverseL2 hL) atTop (𝓝 (torusInverseL2 hL)) := by
  exact ((periodResponse hL).continuous.tendsto _).comp
    (((InnerProductSpace.toDualMap ℝ (periodL2 L)).continuous.tendsto _).comp
      (twoGridKernel_tendsto_L2 hL))

theorem twoGridInverseL2_uniform_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ, ∀ u : periodL2 L, ∀ x : R3,
      |twoGridInverseL2 hL k u x - torusInverseL2 hL u x| ≤
        B * periodMesh L k ^ 2 / √(L ^ 3) * ‖u‖ := by
  obtain ⟨B, hb, hB⟩ := twoGridInverseL2_rate
  refine ⟨B, hb, ?_⟩
  intro L hL k u x
  let T := twoGridInverseL2 hL k - torusInverseL2 hL
  rw [← Real.norm_eq_abs]
  exact ((T u).norm_coe_le_norm x).trans
    ((T.le_opNorm u).trans (mul_le_mul_of_nonneg_right (hB L hL k) (norm_nonneg _)))

end SeedCore.V5.B8Delta
