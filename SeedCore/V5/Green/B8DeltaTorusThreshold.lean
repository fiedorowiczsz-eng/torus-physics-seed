import SeedCore.V5.Green.B8DeltaTorusAsymptotic
import SeedCore.V5.Green.B8DeltaTorusStrong

/-!
Sharp local integrability at the pole of the periodic kernel. Each
finite interpolation is bounded. Its difference from the limiting
kernel therefore has precisely the same critical exponent.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Real
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {p : ℝ≥0∞}

theorem torusGreen_lower_near (hL : 0 < L) :
    ∃ R : ℝ, 0 < R ∧ ball (0 : R3) R ⊆ periodCell L ∧
      ∀ y ∈ ball (0 : R3) R, y ≠ 0 → green y ≤ 2 * torusGreen L y := by
  obtain ⟨A, hA, hu⟩ := torusGreen_window (by positivity : 0 < 1 / (8 * π))
  have ha : 0 < A := by linarith
  refine ⟨L / A, div_pos hL ha, ?_, ?_⟩
  · intro y hy
    exact mem_periodCell_of_abs_lt (mem_period_window hA ((lt_div_iff₀' ha).mp
      (mem_ball_zero_iff.mp hy)))
  · intro y hy hn
    have he := (abs_le.mp (hu L y hn ((lt_div_iff₀' ha).mp (mem_ball_zero_iff.mp hy)))).1
    rw [show green y = (1 / (4 * π)) / ‖y‖ by unfold green; ring,
      div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith [show (1 : ℝ) / (4 * π) = 2 * (1 / (8 * π)) by ring]

theorem memLp_torusGreen_iff (hL : 0 < L) (hp : p ≠ 0) (hTop : p ≠ ∞) :
    MemLp (torusGreen L) p (volume.restrict (periodCell L)) ↔ p.toReal < 3 := by
  refine ⟨fun hm ↦ ?_, memLp_torusGreen hL hp hTop⟩
  obtain ⟨R, hr, hs, hu⟩ := torusGreen_lower_near hL
  have he := (hm.mono_measure (Measure.restrict_mono hs le_rfl)).const_mul 2
  apply (memLp_green_ball_iff hr hp hTop).mp
  refine he.mono' green_locallyIntegrable.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (ball (0 : R3) R) from measurableSet_ball),
    (volume.restrict (ball (0 : R3) R)).ae_ne (0 : R3)] with y hy hn
  rw [Real.norm_eq_abs, abs_of_nonneg (green_nonneg y)]
  exact hu y hy hn

theorem memLp_torusGridKernel_all (hL : 0 < L) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (torusGridKernel L k) p (volume.restrict (periodCell L)) := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hh := periodMesh_pos hL k
  refine MemLp.of_bound (measurable_periodField L k _).aestronglyMeasurable
    (6 / periodMesh L k) ?_
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with y hy
  obtain ⟨i, _, he⟩ := periodField_node hL k hy
  rw [torusGridKernel, he, scaledGreen, Real.norm_eq_abs, abs_div, abs_of_pos hh]
  exact div_le_div_of_nonneg_right (pointGreen_bound k i) hh.le

theorem memLp_torusGridKernel_error_iff (hL : 0 < L) (k : ℕ) (hp : p ≠ 0) (hTop : p ≠ ∞) :
    MemLp (torusGridKernel L k - torusGreen L) p (volume.restrict (periodCell L)) ↔
      p.toReal < 3 := by
  have hu := memLp_torusGridKernel_all hL k p
  rw [← memLp_torusGreen_iff hL hp hTop]
  constructor
  · intro he
    simpa only [sub_sub_cancel] using hu.sub he
  · exact fun hg ↦ hu.sub hg

theorem torusGridKernel_not_L3 (hL : 0 < L) (k : ℕ) :
    ¬ MemLp (torusGridKernel L k - torusGreen L) 3 (volume.restrict (periodCell L)) := by
  rw [memLp_torusGridKernel_error_iff hL k (by norm_num) ENNReal.ofNat_ne_top]
  norm_num

end SeedCore.V5.B8Delta
