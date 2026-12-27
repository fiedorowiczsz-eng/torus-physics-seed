import SeedCore.V5.Green.B8DeltaResponseProjection
import SeedCore.V5.Green.B8DeltaGridPole
import SeedCore.V5.Green.B8DeltaPeriodDual

/-!
Point samples are unbounded in the volume L² norm, even when restricted
to smooth periodic inputs. A shrinking smooth bump gives the same
nonzero SEED solve at every sufficiently small radius.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L r h : ℝ} {k : ℕ}

def samplingBump (L r : ℝ) := cutoff r ∘ wrap L

theorem samplingBump_periodic (hL : 0 < L) (r : ℝ) :
    cubePeriodic L (samplingBump L r) :=
  fun a x ↦ congrArg (cutoff r) (cubePeriodic_wrap hL a x)

theorem samplingBump_coords (hr : 0 < r) (y : R3) (hy : cutoff r y ≠ 0) (a : Fin 3) :
    |y a| ≤ 2 * r := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le y a).trans (not_lt.mp fun ht ↦ hy (cutoff_zero hr ht.le))

theorem samplingBump_smooth (hL : 0 < L) (hr : 0 < r) (hs : 2 * r < L / 2) :
    ContDiff ℝ 4 (samplingBump L r) :=
  periodize_contDiff hL hs (samplingBump_coords hr) (cutoff_smooth r)

theorem grid_zero_iff (hh : 0 < h) (i : Cube k) : grid h i = 0 ↔ i = center k := by
  constructor
  · intro hn
    funext a
    apply Fin.ext
    have he := congrArg (fun x : R3 ↦ x a) hn
    change h * ((i a).val - (↑(k / 2) : ℝ)) = 0 at he
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hh.ne')
  · rintro rfl
    exact grid_center _ _

theorem meshNewton_samplingBump (hL : 0 < L) (hr : 0 < r) (hs : 2 * r < L / 2)
    (hh : 2 * r ≤ periodMesh L k) :
    meshNewton k (periodMesh L k) (samplingBump L r) (center k) =
      pointGreen k (center k) * periodMesh L k ^ 2 := by
  have hp := periodMesh_pos hL k
  have he (i : Cube k) : samplingBump L r (grid (periodMesh L k) i) =
      cutoff r (grid (periodMesh L k) i) :=
    periodize_eq hL hs (samplingBump_coords hr) fun a ↦
      (grid_in_closed_period hp (periodMesh_width L k) i a).trans_lt (by linarith)
  rw [meshNewton_eq, Finset.sum_eq_single (center k)]
  · rw [he, grid_center, cutoff_one hr (by simpa using hr.le), mul_one]
    rfl
  · intro i _ hi
    have hn := (grid_zero_iff hp i).not.mpr hi
    rw [he, cutoff_zero hr (hh.trans ((integralGrid_grid _ i).norm_lower hp hn)), mul_zero]
  · simp

theorem samplingBump_square_tendsto (hL : 0 < L) :
    Tendsto (fun r ↦ ∫ x in periodCell L, samplingBump L r x * samplingBump L r x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := volume.restrict (periodCell L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ 2 * r < L / 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < L / 4 by positivity))] with r hr hs
    exact ⟨hr, by change r < L / 4 at hs; linarith⟩
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun r x ↦ samplingBump L r x * samplingBump L r x) (f := fun _ ↦ (0 : ℝ))
    (l := 𝓝[>] (0 : ℝ)) (fun _ ↦ 1) ?_ ?_ (integrable_const _) ?_
  · rwa [integral_zero] at ht
  · filter_upwards [he] with r hr
    have hc := (samplingBump_smooth hL hr.1 hr.2).continuous
    exact (hc.mul hc).aestronglyMeasurable
  · filter_upwards with r
    filter_upwards with x
    have hh : ‖samplingBump L r x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ samplingBump L r x from unitCut.nonneg)]
      exact unitCut.le_one
    rw [norm_mul]
    exact (mul_le_mul hh hh (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · filter_upwards [μ.ae_ne (0 : R3), ae_restrict_mem (measurableSet_periodCell L)] with x hx hx'
    have hp := half_pos (norm_pos_iff.mpr hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with r hr hs
    change r < ‖x‖ / 2 at hs
    simp only [samplingBump, Function.comp_apply, wrap_on_periodCell hL hx',
      cutoff_zero hr.1 (show 2 * r ≤ ‖x‖ by linarith), zero_mul]

theorem meshNewton_no_L2_bound (hL : 0 < L) (hk : 0 < k) (C : ℝ) :
    ∃ f : R3 → ℝ, cubePeriodic L f ∧ ContDiff ℝ 4 f ∧
      ∃ hf : MemLp f 2 (volume.restrict (periodCell L)),
        C * ‖hf.toLp f‖ < |meshNewton k (periodMesh L k) f (center k)| := by
  have hh := periodMesh_pos hL k
  have hp : 0 < pointGreen k (center k) :=
    (show (0 : ℝ) < 1 / 144 by norm_num).trans_le (chargeGreen_diagonal_lower hk (center k))
  have ht := (samplingBump_square_tendsto hL).sqrt.const_mul C
  rw [sqrt_zero, mul_zero] at ht
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < L / 4 ∧ r < periodMesh L k / 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < L / 4 by positivity)), mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hh))] with r hr h₁ h₂
    exact ⟨hr, h₁, h₂⟩
  obtain ⟨r, ⟨hr, h₁, h₂⟩, hu⟩ := (he.and (ht.eventually (gt_mem_nhds
    (show 0 < pointGreen k (center k) * periodMesh L k ^ 2 by positivity)))).exists
  have hs : 2 * r < L / 2 := by linarith
  have hd := samplingBump_smooth hL hr hs
  have hf := memLp_period_continuous L hd.continuous
  refine ⟨_, samplingBump_periodic hL _, hd, hf, ?_⟩
  rw [meshNewton_samplingBump hL hr hs (by linarith), abs_of_pos (by positivity)]
  have he := periodPair_inner hf hf
  rw [real_inner_self_eq_norm_sq] at he
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp _)), he]
  exact hu

end SeedCore.V5.B8Delta
