import SeedCore.V5.Green.B8DeltaCenteredCube

/-!
The centered fundamental cube maps onto the prescribed fundamental cube
without changing volume. Both directions use finite partitions, and no
regularity of the integrand at a face is needed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h L : ℝ} {x : R3}

theorem integral_centered_wrap (hh : 0 < h) (hw : width k * h = L) {f : R3 → ℝ}
    (hi : IntegrableOn f (periodCell L) volume) :
    (∫ y in placedDomain 0 k h, f (wrap L y)) = ∫ x in periodCell L, f x := by
  let g := (periodCell L).indicator f
  let A := fun t ↦ (fun y ↦ y + cornerJump L t) ⁻¹' placedDomain 0 k h
  have hm (t : CornerBits) : MeasurableSet (A t) :=
    (measurableSet_placedDomain 0 k h).preimage (measurable_id.add_const _)
  have hg : Integrable g volume :=
    (integrable_indicator_iff (measurableSet_periodCell L)).mpr hi
  have hj (t : CornerBits) : Integrable (fun y ↦ g (y - cornerJump L t)) volume := by
    simpa only [sub_eq_add_neg] using hg.comp_add_right (-cornerJump L t)
  have he (t : CornerBits) :
      (∫ y in placedDomain 0 k h, g (y - cornerJump L t)) = ∫ x, (A t).indicator g x := by
    rw [← integral_indicator (measurableSet_placedDomain 0 k h),
      ← integral_add_right_eq_self ((placedDomain 0 k h).indicator
        (fun y ↦ g (y - cornerJump L t))) (cornerJump L t)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x + cornerJump L t ∈ placedDomain 0 k h
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ A t from hx)]
      simp
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ A t from hx)]
  have hs (x : R3) : (∑ t, (A t).indicator g x) = g x := by
    by_cases hx : x ∈ periodCell L
    · obtain ⟨t, ht, hu⟩ := exists_unique_centered_jump hh hw hx
      rw [Finset.sum_eq_single t]
      · exact indicator_of_mem (show x ∈ A t from ht) _
      · intro u _ hn
        exact indicator_of_notMem (show x ∉ A u from fun hy ↦ hn (hu u hy)) g
      · simp
    · have hz : g x = 0 := indicator_of_notMem hx _
      simp [indicator, hz]
  calc
    _ = ∫ y in placedDomain 0 k h, ∑ t, g (y - cornerJump L t) := by
      refine setIntegral_congr_fun (measurableSet_placedDomain 0 k h) fun y hy ↦ ?_
      obtain ⟨t, ht, hu⟩ := exists_unique_period_jump hh hw hy
      rw [Finset.sum_eq_single t]
      · rw [wrap_corner_jump (by rw [← hw]; exact mul_pos (width_pos k) hh) ht]
        exact (indicator_of_mem ht f).symm
      · intro u _ hn
        exact indicator_of_notMem (show y - cornerJump L u ∉ periodCell L from
          fun hy' ↦ hn (hu u hy')) f
      · simp
    _ = ∫ x, g x := by
      rw [integral_finsetSum _ (fun t _ ↦ (hj t).restrict)]
      simp_rw [he]
      rw [← integral_finsetSum _ (fun t _ ↦ hg.indicator (hm t))]
      simp_rw [hs]
    _ = _ := integral_indicator (measurableSet_periodCell L)

end SeedCore.V5.B8Delta
