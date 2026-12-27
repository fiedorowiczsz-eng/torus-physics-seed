import SeedCore.V5.Green.B8DeltaPeriodMove

/-!
Wrapped translations preserve the actual restricted volume, including
for measurable data. Translation invariance on continuous periodic
functions alone would not justify composition on L² classes.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Real

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {v : R3}

theorem integral_periodMove_small (hL : 0 < L) (hv : ∀ a, 0 ≤ v a ∧ v a < L)
    {f : R3 → ℝ} (hi : IntegrableOn f (periodCell L) volume) :
    (∫ x in periodCell L, f (periodMove L v x)) = ∫ x in periodCell L, f x := by
  let g := (periodCell L).indicator f
  let A := fun t ↦ (fun y ↦ y - moveJump L v t) ⁻¹' periodCell L
  have hm (t : CornerBits) : MeasurableSet (A t) :=
    (measurableSet_periodCell L).preimage (measurable_id.sub_const _)
  have hg : Integrable g volume :=
    (integrable_indicator_iff (measurableSet_periodCell L)).mpr hi
  have hj (t : CornerBits) : Integrable (fun y ↦ g (y + moveJump L v t)) volume :=
    hg.comp_add_right _
  have he (t : CornerBits) :
      (∫ y in periodCell L, g (y + moveJump L v t)) = ∫ x, (A t).indicator g x := by
    rw [← integral_indicator (measurableSet_periodCell L),
      ← integral_add_right_eq_self ((periodCell L).indicator
        (fun y ↦ g (y + moveJump L v t))) (-moveJump L v t)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← sub_eq_add_neg]
    by_cases hx : x - moveJump L v t ∈ periodCell L
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ A t from hx), sub_add_cancel]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ A t from hx)]
  have hs (x : R3) : (∑ t, (A t).indicator g x) = g x := by
    by_cases hx : x ∈ periodCell L
    · obtain ⟨t, ht, hu⟩ := periodMove_backward hv hx
      rw [Finset.sum_eq_single t]
      · exact indicator_of_mem (show x ∈ A t from ht) _
      · intro u _ hn
        exact indicator_of_notMem (show x ∉ A u from fun hy ↦ hn (hu u hy)) g
      · simp
    · have hz : g x = 0 := indicator_of_notMem hx _
      simp [indicator, hz]
  calc
    _ = ∫ y in periodCell L, ∑ t, g (y + moveJump L v t) := by
      refine setIntegral_congr_fun (measurableSet_periodCell L) fun y hy ↦ ?_
      obtain ⟨t, ht, hu⟩ := periodMove_forward hv hy
      rw [Finset.sum_eq_single t]
      · rw [periodMove_jump hL ht]
        exact (indicator_of_mem ht f).symm
      · intro u _ hn
        exact indicator_of_notMem (show y + moveJump L v u ∉ periodCell L from
          fun hy' ↦ hn (hu u hy')) f
      · simp
    _ = ∫ x, g x := by
      rw [integral_finsetSum _ (fun t _ ↦ (hj t).restrict)]
      simp_rw [he]
      rw [← integral_finsetSum _ (fun t _ ↦ hg.indicator (hm t))]
      simp_rw [hs]
    _ = _ := integral_indicator (measurableSet_periodCell L)

theorem integral_periodMove (hL : 0 < L) (v : R3) {f : R3 → ℝ}
    (hi : IntegrableOn f (periodCell L) volume) :
    (∫ x in periodCell L, f (periodMove L v x)) = ∫ x in periodCell L, f x := by
  obtain ⟨d, hd, he⟩ := periodMove_reduce hL v
  rw [he]
  exact integral_periodMove_small hL hd hi

theorem periodMove_preserving (hL : 0 < L) (v : R3) :
    MeasurePreserving (periodMove L v) (volume.restrict (periodCell L))
      (volume.restrict (periodCell L)) := by
  let μ := volume.restrict (periodCell L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hm : Measurable (periodMove L v) := (wrap_measurable L).comp (measurable_id.add_const v)
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp
  have hi : Integrable (s.indicator (1 : R3 → ℝ)) μ := (integrable_const 1).indicator hs
  have he := integral_periodMove hL v hi
  change μ.real (periodMove L v ⁻¹' s) = μ.real s
  rw [← integral_indicator_one (μ := μ) (hs.preimage hm), ← integral_indicator_one (μ := μ) hs]
  convert he using 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : periodMove L v x ∈ s
  · rw [indicator_of_mem (show x ∈ periodMove L v ⁻¹' s from hx), indicator_of_mem hx]
    rfl
  · rw [indicator_of_notMem (show x ∉ periodMove L v ⁻¹' s from hx), indicator_of_notMem hx]

end SeedCore.V5.B8Delta
