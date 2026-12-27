import SeedCore.V5.Green.B8DeltaLocalOscillation

/-!
Test the unknown error with the compact Coulomb singularity. After
subtracting the smooth shell, the localized stencil has a uniformly
bounded first absolute moment. No smoothness at the singular site is used.
-/

set_option autoImplicit false

noncomputable section

open Real InnerProductSpace Laplacian Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ} {x : R3}

def probeDefect (h : ℝ) (i : Cube k) :=
  gridLap h (localPole 1) i - h ^ 2 * shellSource 1 (grid h i)

def probeTail := outerKernel 1 - outerKernel 5

theorem probeTail_contDiff : ContDiff ℝ 4 probeTail :=
  (outerKernel_contDiff one_pos).sub (outerKernel_contDiff (by norm_num))

theorem probeTail_compact : HasCompactSupport probeTail := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 10)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_not_gt fun h ↦ hx ?_
  rw [probeTail, Pi.sub_apply, (outerKernel_green one_pos (by linarith : 2 * 1 < ‖x‖)).eq_of_nhds,
    (outerKernel_green (by norm_num : (0 : ℝ) < 5) (by linarith : 2 * 5 < ‖x‖)).eq_of_nhds, sub_self]

theorem probeTail_near (hx : ‖x‖ < 5) : probeTail =ᶠ[𝓝 x] outerKernel 1 := by
  filter_upwards [outerKernel_zero (by norm_num : (0 : ℝ) < 5) hx] with y hy
  rw [probeTail, Pi.sub_apply, hy, sub_zero]

theorem localPole_closed (x : R3) (hx : 2 ≤ ‖x‖) : localPole 1 x = 0 := by
  rw [localPole, Pi.sub_apply, outerKernel, cutoff_zero one_pos (by linarith),
    sub_zero, one_mul, sub_self]

theorem probeDefect_zero (hh : 0 < h) (hs : h ≤ 1) (hk : 2 ≤ (↑(k / 2) : ℝ) * h)
    (i : Cube k) (hi : 3 ≤ ‖grid h i‖) : probeDefect h i = 0 := by
  rw [probeDefect, compact_gridLap_support hh hs hk localPole_closed i (by linarith),
    shellSource_outer one_pos (by linarith), mul_zero, sub_zero]

theorem probeDefect_near (hh : 0 < h) (hs : h ≤ 1) (hk : 2 ≤ (↑(k / 2) : ℝ) * h)
    (i : Cube k) (hi : ‖grid h i‖ < 3) :
    probeDefect h i = freeStencil h green (grid h i) -
      (freeStencil h probeTail (grid h i) + h ^ 2 * Δ probeTail (grid h i)) := by
  have he : freeStencil h probeTail (grid h i) = freeStencil h (outerKernel 1) (grid h i) :=
    freeStencil_congr hh fun y hy ↦ (probeTail_near (by
      linarith [norm_sub_norm_le y (grid h i)] : ‖y‖ < 5)).eq_of_nhds
  have hl := (laplacian_congr_nhds (probeTail_near (by linarith : ‖grid h i‖ < 5))).eq_of_nhds
  have hu : gridLap h (localPole 1) i = freeStencil h (localPole 1) (grid h i) :=
    gridLap_formula hh hk localPole_closed i
  rw [probeDefect, hu, localPole, freeStencil_sub, he, hl, shellSource]
  ring

theorem probeDefect_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 → 2 ≤ (↑(k / 2) : ℝ) * h →
      ∀ i : Cube k, |probeDefect h i| ≤ B * h ^ 4 / siteRadius h i ^ 5 := by
  obtain ⟨A, ha, hA⟩ := freeStencil_green_grid
  obtain ⟨M, hm, hM⟩ := fourth_derivative_bound probeTail_contDiff probeTail_compact
  refine ⟨A + 256 * M, by positivity, ?_⟩
  intro k h hh hs hk i
  have hp := siteRadius_pos hh i
  by_cases hi : ‖grid h i‖ < 3
  · have hd : siteRadius h i ≤ 4 := by unfold siteRadius; linarith
    have hu := freeStencil_taylor hh probeTail_contDiff hM (grid h i)
    rw [probeDefect_near hh hs hk i hi, add_mul, add_div]
    refine (abs_sub _ _).trans (add_le_add (hA h hh k i) (hu.trans ?_))
    calc
      _ = 256 * M * h ^ 4 / (4 : ℝ) ^ 5 := by ring
      _ ≤ _ := by gcongr
  · rw [probeDefect_zero hh hs hk i (le_of_not_gt hi), abs_zero]
    positivity

end SeedCore.V5.B8Delta
