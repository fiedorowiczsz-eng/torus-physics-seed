import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Różniczkowanie całki na przedziale przy ciągłej pochodnej po parametrze -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Filter MeasureTheory
open scoped Topology

/-- Nie żądamy różniczkowalności względem promienia od funkcji podcałkowej.
Ograniczenie na zwartym prostokącie daje całkowalną majorantę. -/
theorem differentiate_integral {a b : ℝ} (hab : a ≤ b) (F D : ℝ → ℝ → ℝ)
    (hF : ∀ t, ContinuousOn (F t) (Icc a b))
    (hD : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc (-1) 1 ×ˢ Icc a b))
    (hd : ∀ r ∈ Icc a b, ∀ t, HasDerivAt (fun s => F s r) (D t r) t) :
    HasDerivAt (fun t => ∫ r in a..b, F t r) (∫ r in a..b, D 0 r) 0 := by
  have hs : Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds neg_one_lt_zero zero_lt_one
  have hD₀ : ContinuousOn (D 0) (Icc a b) :=
    hD.comp' (f := fun r => ((0 : ℝ), r)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨mem_of_mem_nhds hs, hr⟩)
  have hi : ∀ t, IntervalIntegrable (F t) volume a b :=
    fun t => (hF t).intervalIntegrable_of_Icc hab
  have hiD : IntervalIntegrable (D 0) volume a b := hD₀.intervalIntegrable_of_Icc hab
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hrad : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => M) hs
    (.of_forall fun t => (hi t).aestronglyMeasurable_restrict_uIoc)
    (hi 0) hiD.aestronglyMeasurable_restrict_uIoc
    (.of_forall fun r hr t ht => hM (t, r) ⟨ht, hrad hr⟩)
    intervalIntegrable_const
    (.of_forall fun r hr t _ => hd r (hrad hr) t)).2

end SeedCore.V5.B4EY
