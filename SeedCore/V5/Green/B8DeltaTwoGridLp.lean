import SeedCore.V5.Green.B8DeltaTwoGridKernel
import SeedCore.V5.Green.B8DeltaTorusThreshold

/-!
The singularity is preserved exactly, so the error itself is bounded
even though neither kernel belongs to L³. The estimate is given in
actual Mathlib Lp spaces for all exponents in the admissible range.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

variable {L B : ℝ} {k : ℕ} {p : ℝ≥0∞}

theorem period_lp_bound {f : R3 → ℝ} (hL : 0 < L) (hp : p ≠ 0) (hb : 0 ≤ B)
    (hf : AEStronglyMeasurable f (volume.restrict (periodCell L)))
    (hu : ∀ᵐ x ∂volume.restrict (periodCell L), ‖f x‖ ≤ B) :
    lpNorm f p (volume.restrict (periodCell L)) ≤ B * (L ^ 3) ^ p.toReal⁻¹ := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hn : volume.restrict (periodCell L) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, volume_periodCell]
    positivity
  have hm : MemLp (fun _ : R3 ↦ B) p (volume.restrict (periodCell L)) := memLp_const B
  have he := ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_ae_real hf hu)
  rwa [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const hp hn, Real.norm_eq_abs, abs_of_nonneg hb,
    measureReal_def, Measure.restrict_apply_univ, volume_periodCell,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le] at he

theorem twoGridKernel_ae_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, ∀ᵐ x ∂volume.restrict (periodCell L),
      ‖(twoGridKernel L k - torusGreen L) x‖ ≤ B * periodMesh L k ^ 2 / L ^ 3 := by
  obtain ⟨C, hc, hC⟩ := twoGridKernel_rate
  refine ⟨C, hc, ?_⟩
  intro L hL k
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L), physicalKernel_ae hL] with x hx he
  rw [Pi.sub_apply, Real.norm_eq_abs, ← he]
  exact hC L hL k x hx

theorem memLp_twoGridKernel_error (hL : 0 < L) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (twoGridKernel L k - torusGreen L) p (volume.restrict (periodCell L)) := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  obtain ⟨B, _, hB⟩ := twoGridKernel_ae_rate
  exact MemLp.of_bound ((twoGridKernel_measurable L k).aestronglyMeasurable.sub
    (torusGreen_measurable hL)) _ (hB L hL k)

theorem memLp_twoGridKernel_iff (hL : 0 < L) (k : ℕ) (hp : p ≠ 0) (ht : p ≠ ∞) :
    MemLp (twoGridKernel L k) p (volume.restrict (periodCell L)) ↔ p.toReal < 3 := by
  rw [← memLp_torusGreen_iff hL hp ht]
  have he := memLp_twoGridKernel_error hL k p
  constructor
  · intro hm
    simpa only [sub_sub_cancel] using hm.sub he
  · intro hm
    simpa only [sub_add_cancel] using he.add hm

theorem twoGridKernel_lpNorm_error :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, ∀ p : ℝ≥0∞, p ≠ 0 →
      lpNorm (twoGridKernel L k - torusGreen L) p (volume.restrict (periodCell L)) ≤
        B * periodMesh L k ^ 2 / L ^ 3 * (L ^ 3) ^ p.toReal⁻¹ := by
  obtain ⟨B, hb, hB⟩ := twoGridKernel_ae_rate
  refine ⟨B, hb, ?_⟩
  intro L hL k p hp
  exact period_lp_bound hL hp (by positivity)
    (memLp_twoGridKernel_error hL k p).aestronglyMeasurable (hB L hL k)

theorem twoGridKernel_dist_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], ∀ hp : p ≠ 0, ∀ ht : p ≠ ∞, ∀ hq : p.toReal < 3,
      dist (((memLp_twoGridKernel_iff hL k hp ht).mpr hq).toLp (twoGridKernel L k))
        ((memLp_torusGreen hL hp ht hq).toLp (torusGreen L)) ≤
          B * periodMesh L k ^ 2 / L ^ 3 * (L ^ 3) ^ p.toReal⁻¹ := by
  obtain ⟨B, hb, hB⟩ := twoGridKernel_lpNorm_error
  refine ⟨B, hb, ?_⟩
  intro L hL k p _ hp ht hq
  rw [dist_eq_norm]
  change ‖(memLp_twoGridKernel_error hL k p).toLp _‖ ≤ _
  rw [Lp.norm_toLp, toReal_eLpNorm]
  exact hB L hL k p hp

end SeedCore.V5.B8Delta
