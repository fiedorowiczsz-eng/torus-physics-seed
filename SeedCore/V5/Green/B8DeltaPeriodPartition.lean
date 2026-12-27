import SeedCore.V5.Green.B8DeltaPeriod
import SeedCore.V5.Green.B8DeltaMidpoint
import SeedCore.V5.Green.B8DeltaGridLimit

/-!
Physical quadrature by arbitrarily shifted samples. A single translated
reference cell covers the entire prescribed fundamental cube once, for
either parity of the number of grid sites.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set WithLp

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h L : ℝ} {f : R3 → ℝ} {x : R3}

theorem measurableSet_periodCell (L : ℝ) : MeasurableSet (periodCell L) :=
  (MeasurableSet.pi countable_univ fun _ ↦ fun _ ↦ measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp _).measurable

theorem mem_periodCell : x ∈ periodCell L ↔ ∀ a, -(L / 2) ≤ x a ∧ x a < L / 2 := by
  simp [periodCell, Set.mem_pi]

theorem periodCell_integrable (hL : 0 < L) (hf : Continuous f) :
    IntegrableOn f (periodCell L) volume := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) L)).mono_set
  intro y hy
  have he : ‖y‖ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _a : Fin 3, (L / 2) ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have ha := mem_periodCell.mp hy a
        nlinarith
      _ = _ := by simp [nsmul_eq_mul]
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith

/-- Translates the lower grid corner precisely to the lower corner of the cube. -/
def periodOffset (k : ℕ) (h L : ℝ) : R3 :=
  toLp 2 fun _ ↦ (↑(k / 2) : ℝ) * h - L / 2

theorem translated_cell_period (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = L) :
    x + periodOffset k h L ∈ periodCell L ↔ ∃ i : Cube k, x ∈ cell h i := by
  rw [mem_periodCell]
  simp only [PiLp.add_apply, periodOffset]
  constructor
  · intro hx
    let q := fun a ↦ x a / h + (↑(k / 2) : ℝ)
    have hq (a : Fin 3) : 0 ≤ q a ∧ q a < ((k + 1 : ℕ) : ℝ) := by
      have ha := hx a
      unfold q
      push_cast
      rw [← neg_le_iff_add_nonneg, le_div_iff₀ hh,
        ← lt_sub_iff_add_lt, div_lt_iff₀ hh]
      constructor <;> linarith
    let i : Cube k := fun a ↦ ⟨⌊q a⌋₊, (Nat.floor_lt (hq a).1).mpr (hq a).2⟩
    refine ⟨i, mem_cell.mpr fun a ↦ ?_⟩
    have hu : ((i a).val : ℝ) ≤ q a := Nat.floor_le (hq a).1
    have hv : q a < ((i a).val : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold q at hu hv
    rw [grid_apply]
    have hu' := (le_div_iff₀ hh).mp (sub_le_iff_le_add.mpr hu)
    have hv' := (div_lt_iff₀ hh).mp (lt_sub_iff_add_lt.mpr hv)
    constructor <;> linarith
  · rintro ⟨i, hi⟩ a
    have ha := mem_cell.mp hi a
    rw [grid_apply] at ha
    have hu : (↑(i a).val : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (i a).isLt
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (i a).val) hh.le]
    · linarith [mul_le_mul_of_nonneg_right hu hh.le]

theorem periodOffset_grid_mem (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = L)
    (i : Cube k) {u : R3} (hu : u ∈ cell h (center k)) :
    grid h i + (u + periodOffset k h L) ∈ periodCell L := by
  rw [← add_assoc, translated_cell_period hh hw]
  exact ⟨i, (cell_shift _ _ _).mpr hu⟩

theorem period_translated_integral (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = L)
    (hf : Continuous f) :
    (∫ u in cell h (center k),
      ∑ i : Cube k, f (grid h i + (u + periodOffset k h L))) = ∫ y in periodCell L, f y := by
  let g := fun x ↦ (periodCell L).indicator f (x + periodOffset k h L)
  have hi : Integrable g volume :=
    ((integrable_indicator_iff (measurableSet_periodCell L)).mpr
      (periodCell_integrable (L := L) (by rw [← hw]; positivity) hf)).comp_add_right _
  have hs (x : R3) : (∑ i : Cube k, (cell h i).indicator g x) = g x := by
    by_cases hz : g x = 0
    · simp [indicator, hz]
    have hx : x + periodOffset k h L ∈ periodCell L :=
      Classical.byContradiction fun hx ↦ hz (indicator_of_notMem hx _)
    obtain ⟨i, hi'⟩ := (translated_cell_period hh hw).mp hx
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hi' _
    · intro j _ hj
      exact indicator_of_notMem (fun hj' ↦ hj (cell_unique hh hj' hi')) _
    · simp
  calc
    _ = ∫ u in cell h (center k), ∑ i : Cube k, g (grid h i + u) := by
      refine setIntegral_congr_fun (measurableSet_cell h (center k)) fun u hu ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold g
      rw [add_assoc, indicator_of_mem (periodOffset_grid_mem hh hw i hu)]
    _ = ∫ x, g x := by
      rw [integral_finsetSum _ (fun i _ ↦ (hi.comp_add_left (grid h i)).restrict)]
      simp_rw [integral_cell_shift]
      rw [← integral_finsetSum _ (fun i _ ↦ hi.indicator (measurableSet_cell h i))]
      simp_rw [hs]
    _ = _ := by
      unfold g
      rw [integral_add_right_eq_self, integral_indicator (measurableSet_periodCell L)]

/-- The physical average lies within any uniform bound for all shifted grid means. -/
theorem period_mean_bound (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = L) (hf : Continuous f)
    {c E : ℝ} (hb : ∀ u, |gridMean k h (fun x ↦ f (x + u)) - c| ≤ E) :
    |(∫ y in periodCell L, f y) / L ^ 3 - c| ≤ E := by
  let N := (Fintype.card (Cube k) : ℝ)
  let A := cell h (center k)
  let F := fun u ↦ ∑ i : Cube k, f (grid h i + (u + periodOffset k h L))
  have hn : 0 < N := by unfold N; positivity
  have hL : 0 < L := by rw [← hw]; positivity
  have he : L ^ 3 = N * h ^ 3 := by
    rw [← hw, mul_pow]
    unfold N
    rw [cube_card]
    push_cast
    rfl
  have hv : volume.real A = h ^ 3 := by
    rw [measureReal_def, volume_cell, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le]
  have hfin : volume A ≠ ⊤ := by unfold A; rw [volume_cell]; finiteness
  have hi : IntegrableOn F A volume := by
    have hc : Continuous F := by unfold F; fun_prop
    apply (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) (2 * h))).mono_set
    intro x hx
    have hu := cell_distance hh hx
    simpa using hu
  have hu : ‖∫ u in A, F u - N * c‖ ≤ ∫ _ in A, N * E := by
    refine norm_integral_le_of_norm_le (integrableOn_const hfin) ?_
    filter_upwards with u
    have hb' : |F u / N - c| ≤ E := hb (u + periodOffset k h L)
    rw [Real.norm_eq_abs, show F u - N * c = N * (F u / N - c) by
      rw [mul_sub, mul_div_cancel₀ _ hn.ne'],
      abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left hb' hn.le
  have hEq : (∫ u in A, F u) = ∫ y in periodCell L, f y := period_translated_integral hh hw hf
  rw [Real.norm_eq_abs, integral_sub hi (integrableOn_const (C := N * c) hfin), hEq,
    setIntegral_const, setIntegral_const, hv, smul_eq_mul, smul_eq_mul] at hu
  rw [show (∫ y in periodCell L, f y) / L ^ 3 - c =
    ((∫ y in periodCell L, f y) - L ^ 3 * c) / L ^ 3 by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < L ^ 3), div_le_iff₀ (by positivity), he]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hu

end SeedCore.V5.B8Delta
