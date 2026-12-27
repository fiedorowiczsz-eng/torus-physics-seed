import SeedCore.V5.EYMH.B4EYSmoothTest

/-! # Od małych testów gładkich do pełnego równania słabego -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Filter MeasureTheory

variable {a b : ℝ} {P Q : ℝ → ℝ}

theorem weak_iff_smooth (hab : a < b) (hp : ContinuousOn P (Icc a b))
    (hq : ContinuousOn Q (Icc a b)) :
    WeakEL a b P Q ↔ ∀ v, Test a b v → (∫ r in a..b, Q r * v r + P r * deriv v r) = 0 := by
  constructor
  · exact fun h v hv => h v hv.c1 hv.ends.1 hv.ends.2
  intro hw
  obtain ⟨U, hu, hd⟩ := exists_primitive hab.le hq
  have hwU := weak_of_derivative hab.le hu hq (fun r hr => hd r (mem_Icc_of_Ioo hr))
  let g : ℝ → ℝ := fun r => P r - U r
  have hc : ContinuousOn g (Icc a b) := hp.sub hu
  have hg : ∀ v, Test a b v → (∫ r in a..b, g r * deriv v r) = 0 := by
    intro v hv
    have h₁ : IntervalIntegrable (fun r => Q r * v r + P r * deriv v r) volume a b :=
      ((hq.mul hv.c1.cont).add (hp.mul hv.c1.contDeriv)).intervalIntegrable_of_Icc hab.le
    have h₂ : IntervalIntegrable (fun r => Q r * v r + U r * deriv v r) volume a b :=
      ((hq.mul hv.c1.cont).add (hu.mul hv.c1.contDeriv)).intervalIntegrable_of_Icc hab.le
    calc
      _ = ∫ r in a..b, (Q r * v r + P r * deriv v r) - (Q r * v r + U r * deriv v r) :=
        intervalIntegral.integral_congr fun _ _ => by unfold g; ring
      _ = 0 := by
        rw [intervalIntegral.integral_sub h₁ h₂, hw v hv,
          hwU v hv.c1 hv.ends.1 hv.ends.2, sub_self]
  obtain ⟨c, hconst⟩ := constant_of_smooth_derivative_tests hab hc hg
  refine weak_of_derivative hab.le hp hq ?_
  intro x hx
  refine ((hd x (mem_Icc_of_Ioo hx)).add_const c).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with r hr
  exact sub_eq_iff_eq_add'.mp (hconst r hr)

end SeedCore.V5.B4EY
