import SeedCore.V5.Green.B8DeltaPeriodicInverse
import SeedCore.V5.Green.B8DeltaGlobalLimit

/-!
Comparison in a single fixed physical period. Translate the cells by their
exact offset for each parity. Every cell has volume h³, the union is the
half-open cube, and all samples are within distance 2h of their cells.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter WithLp
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h L : ℝ} {x : R3}

theorem periodCell_ae_interior (L : ℝ) :
    ∀ᵐ y ∂volume.restrict (periodCell L), ∀ a, |y a| < L / 2 := by
  let D : Set R3 := ofLp ⁻¹' Set.pi univ (fun _ : Fin 3 ↦ Ioo (-(L / 2)) (L / 2))
  have hm : MeasurableSet (Set.pi univ (fun _ : Fin 3 ↦ Ioo (-(L / 2)) (L / 2))) :=
    MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ioo
  have hd : MeasurableSet D := hm.preimage (PiLp.volume_preserving_ofLp _).measurable
  have hv : volume D = volume (periodCell L) := by
    rw [volume_periodCell]
    unfold D
    rw [← Measure.map_apply (PiLp.volume_preserving_ofLp _).measurable hm,
      (PiLp.volume_preserving_ofLp _).map_eq]
    simp [volume_pi_pi, Real.volume_Ioo, show L / 2 - -(L / 2) = L by ring]
  have hs : D ⊆ periodCell L := by
    intro y hy a ha
    exact ⟨(hy a ha).1.le, (hy a ha).2⟩
  have he := ae_eq_of_subset_of_measure_ge hs hv.ge hd.nullMeasurableSet
    (by rw [volume_periodCell]; finiteness)
  rw [← Measure.restrict_congr_set he]
  filter_upwards [ae_restrict_mem hd] with y hy
  exact fun a ↦ abs_lt.mpr (hy a (mem_univ _))

theorem periodCell_subset_closedBall (L : ℝ) :
    periodCell L ⊆ closedBall (0 : R3) L := by
  intro y hy
  obtain ⟨a, ha⟩ := exists_large_coord y
  have hv := mem_periodCell.mp hy a
  have hu : |y a| ≤ L / 2 := abs_le.mpr ⟨hv.1, hv.2.le⟩
  rw [mem_closedBall, dist_zero_right]
  linarith

theorem grid_in_closed_period (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = L) (i : Cube k) :
    ∀ a, |grid h i a| ≤ L / 2 := by
  intro a
  linarith [grid_coord_half_period hh i a]

theorem period_offset_bounds (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = L) (a : Fin 3) :
    -h ≤ periodOffset k h L a ∧ periodOffset k h L a ≤ 0 := by
  have h₁ : (k : ℝ) ≤ 2 * (↑(k / 2) : ℝ) + 1 :=
    by exact_mod_cast (show k ≤ 2 * (k / 2) + 1 by omega)
  change -h ≤ (↑(k / 2) : ℝ) * h - L / 2 ∧ (↑(k / 2) : ℝ) * h - L / 2 ≤ 0
  constructor <;> linarith [grid_end_le k hh, mul_le_mul_of_nonneg_right h₁ hh.le]

theorem period_cell_distance (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = L)
    {i : Cube k} (hi : x - periodOffset k h L ∈ cell h i) :
    ‖grid h i - x‖ ≤ 2 * h := by
  have he : ‖grid h i - x‖ ^ 2 ≤ 3 * h ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _a : Fin 3, h ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [PiLp.sub_apply, ← sq_abs]
        have ha := mem_cell.mp hi a
        rw [PiLp.sub_apply] at ha
        have h₁ := period_offset_bounds hh hw a
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith

def periodField (L : ℝ) (k : ℕ) (u : Cube k → ℝ) (x : R3) :=
  cellField (periodMesh L k) u (x - periodOffset k (periodMesh L k) L)

def torusGridKernel (L : ℝ) (k : ℕ) := periodField L k (scaledGreen (periodMesh L k))

theorem measurable_periodField (L : ℝ) (k : ℕ) (u : Cube k → ℝ) : Measurable (periodField L k u) := by
  have hm : Measurable (cellField (periodMesh L k) u) :=
    Finset.measurable_fun_sum _ fun i _ ↦
      measurable_const.indicator (measurableSet_cell (periodMesh L k) i)
  exact hm.comp (measurable_id.sub measurable_const)

theorem periodField_node (hL : 0 < L) (k : ℕ) (hx : x ∈ periodCell L) :
    ∃ i : Cube k, ‖grid (periodMesh L k) i - x‖ ≤ 2 * periodMesh L k ∧
      ∀ u, periodField L k u x = u i := by
  have hh := periodMesh_pos hL k
  have hw := periodMesh_width L k
  obtain ⟨i, hi⟩ := (translated_cell_period (x := x - periodOffset k (periodMesh L k) L) hh hw).mp
    (by rwa [sub_add_cancel])
  exact ⟨i, period_cell_distance hh hw hi, fun u ↦ cellField_eq hh u hi⟩

theorem periodField_integral (hL : 0 < L) (k : ℕ) (u : Cube k → ℝ) :
    (∫ y in periodCell L, periodField L k u y) = ∑ i, periodMesh L k ^ 3 * u i := by
  have hh := periodMesh_pos hL k
  have hz (x : R3) (hx : x ∉ periodCell L) : periodField L k u x = 0 := by
    unfold periodField cellField
    refine Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hi ↦ hx ?_) _
    simpa only [sub_add_cancel] using
      (translated_cell_period hh (periodMesh_width L k)).mpr ⟨i, hi⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  unfold periodField
  rw [integral_sub_right_eq_self]
  unfold cellField
  rw [integral_finsetSum _ (fun i _ ↦ cellIndicator_integrable _ i _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_cell _ i), measureReal_def,
    volume_cell, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, smul_eq_mul]

theorem torusGridKernel_bound (hL : 0 < L) (k : ℕ) (hx : x ∈ periodCell L) (hne : x ≠ 0) :
    |torusGridKernel L k x| ≤ greenConstant / ‖x‖ := by
  obtain ⟨i, hi, he⟩ := periodField_node hL k hx
  have ha := norm_sub_norm_le x (grid (periodMesh L k) i)
  rw [norm_sub_rev] at ha
  have hu : ‖x‖ ≤ ‖grid (periodMesh L k) i‖ + 2 * periodMesh L k := by linarith
  rw [torusGridKernel, he, le_div_iff₀ (norm_pos_iff.mpr hne)]
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans
    (scaledGreen_radial_bound (periodMesh_pos hL k) i)

def periodTest (L : ℝ) (k : ℕ) (f : R3 → ℝ) :=
  periodField L k (fun i ↦ f (grid (periodMesh L k) i))

theorem periodTest_tendsto (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f)
    (hx : x ∈ periodCell L) :
    Tendsto (fun k ↦ periodTest L k f x) atTop (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) ε hε
  filter_upwards [(periodMesh_tendsto L).eventually (gt_mem_nhds (half_pos hδ))] with k hk
  obtain ⟨i, hi, hu⟩ := periodField_node hL k hx
  rw [periodTest, hu]
  apply he
  rw [dist_eq_norm]
  change periodMesh L k < δ / 2 at hk
  linarith

theorem periodTest_bound (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, x ∈ periodCell L → ‖periodTest L k f x‖ ≤ C := by
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : R3) L).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hc 0 (mem_closedBall_self hL.le)), ?_⟩
  intro k y hy
  obtain ⟨i, _, he⟩ := periodField_node hL k hy
  rw [periodTest, he]
  apply hc
  rw [mem_closedBall, dist_zero_right]
  obtain ⟨a, ha⟩ := exists_large_coord (grid (periodMesh L k) i)
  linarith [grid_in_closed_period (periodMesh_pos hL k) (periodMesh_width L k) i a]

theorem period_cellSum_limit (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) :
    Tendsto (fun k ↦ cellSum k (periodMesh L k) f) atTop (𝓝 (∫ y in periodCell L, f y)) := by
  obtain ⟨C, _, hc⟩ := periodTest_bound hL hf
  have hi : IntegrableOn (fun _ : R3 ↦ C) (periodCell L) volume :=
    integrableOn_const (by rw [volume_periodCell]; finiteness)
  have he := tendsto_integral_of_dominated_convergence (F := fun k ↦ periodTest L k f)
    (f := f) (fun _ ↦ C) (fun k ↦ (measurable_periodField L k _).aestronglyMeasurable) hi
    (fun k ↦ (ae_restrict_mem (measurableSet_periodCell L)).mono (fun x hx ↦ hc k x hx))
    ((ae_restrict_mem (measurableSet_periodCell L)).mono fun _ hx ↦ periodTest_tendsto hL hf hx)
  simpa only [periodTest, periodField_integral hL, cellSum] using he

theorem torusGridKernel_integral (hL : 0 < L) (k : ℕ) (f : R3 → ℝ) :
    (∫ y in periodCell L, torusGridKernel L k y * periodTest L k f y) =
      sampledPotential k (periodMesh L k) f := by
  let u := fun i : Cube k ↦ scaledGreen (periodMesh L k) i * f (grid (periodMesh L k) i)
  calc
    _ = ∫ y in periodCell L, periodField L k u y := by
      refine setIntegral_congr_fun (measurableSet_periodCell L) fun y hy ↦ ?_
      obtain ⟨i, _, he⟩ := periodField_node hL k hy
      rw [torusGridKernel, periodTest, he, he, he]
    _ = _ := by
      rw [periodField_integral hL, sampledPotential]
      simp only [u, scaledGreen, mul_assoc]

end SeedCore.V5.B8Delta
