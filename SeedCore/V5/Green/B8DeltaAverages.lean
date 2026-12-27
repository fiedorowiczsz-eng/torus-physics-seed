import SeedCore.V5.Green.B8DeltaCells

/-!
Convergence of finite-volume sampling of a continuous compact test.
All bounds are uniform over sufficiently fine grids containing the support.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {f : R3 → ℝ}

def cellSum (k : ℕ) (h : ℝ) (f : R3 → ℝ) : ℝ :=
  ∑ i : Cube k, h ^ 3 * f (grid h i)

theorem cellSum_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun j ↦ cellSum (k j) (h j) f) l (𝓝 (∫ x, f x)) := by
  obtain ⟨R, _, hs⟩ := compact_test_bound hc
  let S := closedBall (0 : R3) (R + 2)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hfin : volume S ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  let V := volume.real S
  have hv : 0 ≤ V := measureReal_nonneg
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let η := ε / (V + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) η hη
  have ht := hh.mono_right nhdsWithin_le_nhds
  filter_upwards [hh.eventually self_mem_nhdsWithin, ht.eventually (ge_mem_nhds one_pos),
    ht.eventually (gt_mem_nhds (half_pos hd)), (half_width_tendsto hh hL).eventually (eventually_ge_atTop (R + 2))]
    with j hj hj1 hjd hLj
  change 0 < h j at hj
  change h j < d / 2 at hjd
  change R + 2 ≤ (↑(k j / 2) : ℝ) * h j at hLj
  have hb : ∀ x, ‖cellApprox (k j) (h j) f x - f x‖ ≤ S.indicator (fun _ ↦ η) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hx' : ‖x‖ ≤ R + 2 := by simpa [S] using hx
      obtain ⟨i, hi⟩ := cell_exists hj (hx'.trans hLj)
      rw [cellApprox_eq hj f hi, ← dist_eq_norm]
      apply le_of_lt
      apply hu
      rw [dist_eq_norm]
      linarith [cell_distance hj hi]
    · have hx' : R + 2 < ‖x‖ := by simpa [S] using hx
      rw [indicator_of_notMem hx, cellApprox_support (k j) hj hj1 hs hx'.le,
        hs x (by linarith), sub_zero, norm_zero]
  have hi : Integrable (S.indicator (fun _ ↦ η)) volume :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfin)
  rw [dist_eq_norm, cellSum, ← integral_cellApprox (k j) hj,
    ← integral_sub (cellApprox_integrable _ _ _) (hf.integrable_of_hasCompactSupport hc)]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hb)).trans_lt ?_
  rw [integral_indicator_const _ hS, smul_eq_mul]
  change V * η < ε
  have he : (V + 1) * η = ε := by
    unfold η
    field_simp
  linarith

end SeedCore.V5.B8Delta
