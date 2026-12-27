import SeedCore.V5.Green.B8DeltaResponseProjection
import SeedCore.V5.Green.B8DeltaResponseMean
import SeedCore.V5.Green.B8DeltaRawOperator

/-!
The normalized reconstruction uses one additional volume integral of
the reconstructed kernel. It kills the zero mode exactly and has no
larger L² to uniform operator error. The improvement over the response
of the piecewise constant kernel is uniform in the period.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter
open scoped BoundedContinuousFunction Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ}

def normalizedTwoGrid (hL : 0 < L) (k : ℕ) :=
  periodResponse hL (periodPair (memLp_periodNormalized (memLp_twoGridKernel_two hL k)))

theorem normalizedTwoGrid_periodic (hL : 0 < L) (k : ℕ) (u : periodL2 L) :
    cubePeriodic L (normalizedTwoGrid hL k u) :=
  periodResponse_periodic hL _ u

theorem normalizedTwoGrid_zero (hL : 0 < L) (k : ℕ) :
    (∫ y in periodCell L, periodNormalized L (twoGridKernel L k) y) = 0 := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  exact integral_periodNormalized_zero hL ((memLp_twoGridKernel_two hL k).integrable (by norm_num))

theorem normalizedTwoGrid_zero_mean (hL : 0 < L) (k : ℕ) (u : periodL2 L) :
    (∫ x in periodCell L, normalizedTwoGrid hL k u x) = 0 := by
  rw [normalizedTwoGrid, periodResponse_mass, normalizedTwoGrid_zero hL k, zero_mul]

theorem normalizedTwoGrid_constant (hL : 0 < L) (k : ℕ) (c : ℝ)
    (hc : MemLp (fun _ : R3 ↦ c) 2 (volume.restrict (periodCell L))) :
    normalizedTwoGrid hL k (hc.toLp (fun _ ↦ c)) = 0 := by
  ext x
  rw [normalizedTwoGrid, periodResponse_constant hL _ c hc x, normalizedTwoGrid_zero hL k, zero_mul]
  rfl

theorem normalizedTwoGrid_exact_gain (hL : 0 < L) (k : ℕ) :
    ‖twoGridInverseL2 hL k - torusInverseL2 hL‖ ^ 2 =
      ‖normalizedTwoGrid hL k - torusInverseL2 hL‖ ^ 2 +
        L ^ 3 * periodMean L (twoGridKernel L k) ^ 2 :=
  periodResponse_projection hL (memLp_twoGridKernel_two hL k)

theorem normalizedTwoGrid_le (hL : 0 < L) (k : ℕ) :
    ‖normalizedTwoGrid hL k - torusInverseL2 hL‖ ≤ ‖twoGridInverseL2 hL k - torusInverseL2 hL‖ := by
  refine le_of_sq_le_sq ?_ (ContinuousLinearMap.opNorm_nonneg _)
  rw [normalizedTwoGrid_exact_gain]
  exact le_add_of_nonneg_right (by positivity)

theorem normalizedTwoGrid_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      ‖normalizedTwoGrid hL k - torusInverseL2 hL‖ ≤ B * periodMesh L k ^ 2 / √(L ^ 3) := by
  obtain ⟨B, hb, hB⟩ := twoGridInverseL2_rate
  exact ⟨B, hb, fun L hL k ↦ (normalizedTwoGrid_le hL k).trans (hB L hL k)⟩

theorem normalizedTwoGrid_tendsto (hL : 0 < L) :
    Tendsto (normalizedTwoGrid hL) atTop (𝓝 (torusInverseL2 hL)) := by
  have ht : Tendsto (fun k ↦ (memLp_periodNormalized (memLp_twoGridKernel_two hL k)).toLp
      (periodNormalized L (twoGridKernel L k))) atTop
      (𝓝 ((memLp_torusGreen_two hL).toLp (torusGreen L))) := by
    have he := tendsto_iff_dist_tendsto_zero.mp (twoGridKernel_tendsto_L2 hL)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) ?_ he)
    intro k
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [periodNormalized_dist_sq hL (memLp_twoGridKernel_two hL k)]
    exact le_add_of_nonneg_right (by positivity)
  exact ((periodResponse hL).continuous.tendsto _).comp
    (((InnerProductSpace.toDualMap ℝ (periodL2 L)).continuous.tendsto _).comp ht)

theorem normalizedTwoGrid_relative_rate :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      ‖normalizedTwoGrid hL k - torusInverseL2 hL‖ * √(width k ^ 3) ≤
        A * ‖rawKernelResponse hL k - torusInverseL2 hL‖ := by
  obtain ⟨B, hb, hB⟩ := normalizedTwoGrid_rate
  obtain ⟨c, _, hc, _, hu⟩ := rawKernelResponse_sharp
  refine ⟨B / c, by positivity, ?_⟩
  intro L hL k
  have hh := periodMesh_pos hL k
  have hw := width_pos k
  refine (mul_le_mul_of_nonneg_right (hB L hL k) (sqrt_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hu L hL k).1 (by positivity))
  have he : √(L ^ 3) = √(width k ^ 3) * periodMesh L k * √(periodMesh L k) := by
    conv_lhs => rw [← periodMesh_width L k]
    rw [mul_pow, Real.sqrt_mul (by positivity), pow_succ (periodMesh L k) 2,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le, mul_assoc]
    rfl
  rw [he]
  field_simp
  rw [Real.sq_sqrt hh.le]

end SeedCore.V5.B8Delta
