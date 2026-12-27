import SeedCore.V5.Green.B8DeltaCells
import SeedCore.V5.Green.B8DeltaIntegrability
import SeedCore.V5.Green.B8DeltaSquare
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
Sharp local membership in the actual Lp spaces. The obstruction for large
exponents persists after subtraction of every finite cell field.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

variable {p : ℝ≥0∞} {R : ℝ} {S : Set R3}

theorem memLp_green_iff_integrable_power (μ : Measure R3) (hp : p ≠ 0) (hTop : p ≠ ∞) :
    MemLp green p μ ↔ Integrable (fun x ↦ green x ^ p.toReal) μ := by
  have hm : AEStronglyMeasurable green μ :=
    (show Measurable green by unfold green; fun_prop).aestronglyMeasurable
  have he := memLp_norm_rpow_iff (p := p) hm hp hTop
  rw [ENNReal.div_self hp hTop, memLp_one_iff_integrable] at he
  simpa only [Real.norm_eq_abs, abs_of_nonneg (green_nonneg _)] using he.symm

theorem memLp_green_ball_iff (hR : 0 < R) (hp : p ≠ 0) (hTop : p ≠ ∞) :
    MemLp green p (volume.restrict (ball (0 : R3) R)) ↔ p.toReal < 3 :=
  (memLp_green_iff_integrable_power _ hp hTop).trans (green_power_integrableOn_ball_iff hR _)

theorem memLp_green_compact (hS : IsCompact S) (hp : p ≠ 0) (hTop : p ≠ ∞)
    (hp' : p.toReal < 3) : MemLp green p (volume.restrict S) := by
  obtain ⟨r, hr, hu⟩ := hS.isBounded.exists_pos_norm_lt
  exact ((memLp_green_ball_iff hr hp hTop).mpr hp').mono_measure
    (Measure.restrict_mono (fun x hx ↦ mem_ball_zero_iff.mpr (hu x hx)) le_rfl)

theorem not_memLp_green (hp : p ≠ 0) (hTop : p ≠ ∞) : ¬ MemLp green p volume :=
  fun h ↦ green_power_not_integrable p.toReal ((memLp_green_iff_integrable_power _ hp hTop).mp h)

theorem memLp_cellField {k : ℕ} (h : ℝ) (u : Cube k → ℝ) (p : ℝ≥0∞) :
    MemLp (cellField h u) p volume := by
  unfold cellField
  refine memLp_finsetSum _ fun i _ ↦ ?_
  exact memLp_indicator_const p (measurableSet_cell h i).nullMeasurableSet (u i)
    (.inr (by rw [volume_cell]; finiteness))

theorem memLp_cellField_sub_green_iff {k : ℕ} (h : ℝ) (u : Cube k → ℝ)
    (hR : 0 < R) (hp : p ≠ 0) (hTop : p ≠ ∞) :
    MemLp (cellField h u - green) p (volume.restrict (ball (0 : R3) R)) ↔ p.toReal < 3 := by
  have hu := (memLp_cellField h u p).restrict (ball (0 : R3) R)
  rw [← memLp_green_ball_iff hR hp hTop]
  constructor
  · intro he
    simpa only [sub_sub_cancel] using hu.sub he
  · exact fun hg ↦ hu.sub hg

theorem not_memLp_cellField_sub_green {k : ℕ} (h : ℝ) (u : Cube k → ℝ)
    (hp : p ≠ 0) (hTop : p ≠ ∞) : ¬ MemLp (cellField h u - green) p volume := by
  intro he
  apply not_memLp_green hp hTop
  simpa only [sub_sub_cancel] using (memLp_cellField h u p).sub he

theorem tendsto_toLp_of_integral_power {α : Type*} {l : Filter α} {μ : Measure R3}
    [Fact (1 ≤ p)] (hp : p ≠ 0) (hTop : p ≠ ∞)
    {f : α → R3 → ℝ} {g : R3 → ℝ} (hf : ∀ j, MemLp (f j) p μ) (hg : MemLp g p μ)
    (he : Tendsto (fun j ↦ ∫ x, ‖f j x - g x‖ ^ p.toReal ∂μ) l (𝓝 0)) :
    Tendsto (fun j ↦ (hf j).toLp (f j)) l (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (he.rpow_const_nhds_zero (inv_pos.mpr (ENNReal.toReal_pos hp hTop))).congr'
    (Eventually.of_forall fun j ↦ ?_)
  change _ = ‖((hf j).sub hg).toLp (f j - g)‖
  simp only [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp hTop ((hf j).sub hg).aestronglyMeasurable,
    Pi.sub_apply]

theorem memLp_greenReg_error (ε : ℝ) : MemLp (greenReg ε - green) 2 volume := by
  by_cases hz : ε = 0
  · rw [hz, greenReg_zero, sub_self]
    exact MemLp.zero
  have hm : Measurable (greenReg ε - green) := by
    unfold green greenReg
    fun_prop
  have he : greenReg |ε| = greenReg ε := by
    funext x
    simp only [greenReg, sq_abs]
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, ← he]
  exact integrable_greenReg_square (abs_pos.mpr hz)

/-- L² is used for the difference, since the free-space kernel itself
does not belong to L² over the whole space. -/
def greenRegError (ε : ℝ) : Lp ℝ 2 (volume : Measure R3) :=
  (memLp_greenReg_error ε).toLp (greenReg ε - green)

theorem greenRegError_norm {ε : ℝ} (hε : 0 < ε) :
    ‖greenRegError ε‖ = Real.sqrt (ε * ((2 - Real.pi / 2) / (4 * Real.pi))) := by
  rw [greenRegError, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      (memLp_greenReg_error ε).aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.sqrt_eq_rpow, one_div (2 : ℝ)]
  simp only [Pi.sub_apply, Real.rpow_two, integral_greenReg_square hε]

theorem greenRegError_tendsto : Tendsto greenRegError (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hu := greenReg_L2_error.sqrt
  rw [Real.sqrt_zero] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [greenRegError_norm hε, integral_greenReg_square hε]

end SeedCore.V5.B8Delta
