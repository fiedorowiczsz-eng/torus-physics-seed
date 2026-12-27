import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Abel

/-!
The length coordinate on a compact segment. Positive continuous speeds are
continued by their endpoint values only to obtain a global order isomorphism.
No equation for a ray is assumed here.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology Interval


variable {a b : ℝ} {w : ℝ → ℝ}

/-- The length coordinate is the integral of the speed on the segment;
its inverse has the reciprocal speed as derivative. -/
structure LengthCoordinate (w : ℝ → ℝ) (a b : ℝ) (σ : ℝ ≃o ℝ) : Prop where
  smooth : ContDiff ℝ 1 σ
  inverseSmooth : ContDiff ℝ 1 σ.symm
  value : ∀ t ∈ Icc a b, σ t = ∫ u in a..t, w u
  forward : ∀ t ∈ Icc a b, HasDerivAt σ (w t) t
  backward : ∀ s ∈ Icc (σ a) (σ b), HasDerivAt σ.symm (w (σ.symm s))⁻¹ s

theorem inverse_mem_Icc {σ : ℝ ≃o ℝ} {s : ℝ} (hs : s ∈ Icc (σ a) (σ b)) :
    σ.symm s ∈ Icc a b :=
  ⟨by simpa only [OrderIso.symm_apply_apply] using σ.symm.monotone hs.1,
    by simpa only [OrderIso.symm_apply_apply] using σ.symm.monotone hs.2⟩

theorem inverse_mem_Ioo {σ : ℝ ≃o ℝ} {s : ℝ} (hs : s ∈ Ioo (σ a) (σ b)) :
    σ.symm s ∈ Ioo a b :=
  ⟨by simpa only [OrderIso.symm_apply_apply] using σ.symm.strictMono hs.1,
    by simpa only [OrderIso.symm_apply_apply] using σ.symm.strictMono hs.2⟩

/-- Linear tails imply that the primitive of the clamped speed is onto. -/
theorem clamped_primitive_surjective (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < w t) :
    Function.Surjective (fun t => ∫ u in a..t, IccExtend hab (fun r : Icc a b => w r) u) := by
  let W := IccExtend hab (fun r : Icc a b => w r)
  have hc : Continuous W := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hw)
  let S : ℝ → ℝ := fun t => ∫ u in a..t, W u
  have hs : Continuous S := continuous_iff_continuousAt.mpr fun t =>
    (hc.integral_hasStrictDerivAt a t).hasDerivAt.continuousAt
  have wa := hpos a (left_mem_Icc.mpr hab)
  have wb := hpos b (right_mem_Icc.mpr hab)
  change Function.Surjective S
  intro y
  by_cases hl : y < 0
  · let t := a + y / w a
    have ht : t ≤ a := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hl.le wa.le)
    have he : EqOn W (fun _ => w a) (uIcc a t) := by
      rw [uIcc_of_ge ht]
      exact fun _ hx => IccExtend_of_le_left hab _ hx.2
    refine ⟨t, (integral_congr he).trans ?_⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, show t - a = y / w a by simp [t], div_mul_cancel₀ _ wa.ne']
  by_cases hr : S b < y
  · let t := b + (y - S b) / w b
    have ht : b ≤ t := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hr.le) wb.le)
    have he : EqOn W (fun _ => w b) (uIcc b t) := by
      rw [uIcc_of_le ht]
      exact fun _ hx => IccExtend_of_right_le hab _ hx.1
    have htail : (∫ u in b..t, W u) = y - S b := by
      rw [integral_congr he, intervalIntegral.integral_const, smul_eq_mul,
        show t - b = (y - S b) / w b by simp [t], div_mul_cancel₀ _ wb.ne']
    have hadd : S b + (∫ u in b..t, W u) = S t :=
      integral_add_adjacent_intervals (hc.intervalIntegrable a b) (hc.intervalIntegrable b t)
    exact ⟨t, by rw [← hadd, htail]; abel⟩
  have ha : S a = 0 := integral_same
  obtain ⟨t, _, he⟩ := intermediate_value_Icc hab hs.continuousOn
    (show y ∈ Icc (S a) (S b) from ⟨ha.trans_le (le_of_not_gt hl), le_of_not_gt hr⟩)
  exact ⟨t, he⟩

/-- Construction of a strictly increasing length coordinate from speed alone. -/
theorem exists_lengthCoordinate (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < w t) : ∃ σ : ℝ ≃o ℝ, LengthCoordinate w a b σ := by
  let W := IccExtend hab (fun r : Icc a b => w r)
  have hc : Continuous W := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hw)
  have he : EqOn W w (Icc a b) := fun _ ht => IccExtend_of_mem hab _ ht
  have hp (t : ℝ) : 0 < W t := hpos _ (projIcc a b hab t).property
  let S : ℝ → ℝ := fun t => ∫ u in a..t, W u
  have hd (t : ℝ) : HasDerivAt S (W t) t := (hc.integral_hasStrictDerivAt a t).hasDerivAt
  have hm : StrictMono S := strictMono_of_deriv_pos fun t => by rw [(hd t).deriv]; exact hp t
  let σ : ℝ ≃o ℝ := hm.orderIsoOfSurjective S (clamped_primitive_surjective hab hw hpos)
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt σ (w t) t :=
    (hd t).congr_deriv (he ht)
  have hi (s : ℝ) : HasDerivAt σ.symm (W (σ.symm s))⁻¹ s :=
    HasDerivAt.of_local_left_inverse (f := σ) σ.symm.continuous.continuousAt
      (hd _) (hp _).ne' (Eventually.of_forall σ.apply_symm_apply)
  refine ⟨σ, ?_, ?_, ?_, hf, ?_⟩
  · change ContDiff ℝ 1 S
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [show deriv S = W from funext fun t => (hd t).deriv]
    exact hc
  · refine contDiff_one_iff_deriv.mpr ⟨fun s => (hi s).differentiableAt, ?_⟩
    rw [show deriv σ.symm = fun s => (W (σ.symm s))⁻¹ from funext fun s => (hi s).deriv]
    exact (hc.comp σ.symm.continuous).inv₀ (fun _ => (hp _).ne')
  · intro t ht
    change (∫ u in a..t, W u) = _
    apply integral_congr
    rw [uIcc_of_le ht.1]
    exact he.mono (Icc_subset_Icc_right ht.2)
  · intro s hs
    exact (hi s).congr_deriv (congrArg Inv.inv (he (inverse_mem_Icc hs)))

end SeedCore.V5.B5Ray
