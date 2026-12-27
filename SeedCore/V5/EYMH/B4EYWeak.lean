import SeedCore.V5.EYMH.B4EYBase
import SeedCore.V5.EYMH.B4EYFundamental
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lemat du Bois-Reymonda z dowodem regularności pędu

Ciągły pęd `P` i ciągła siła `Q` spełniają słabe równanie testowe wtedy
i tylko wtedy, gdy pęd ma na wnętrzu pochodną `Q`. Różniczkowalność
pędu nie jest założeniem kierunku od stacjonarności do równań.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set MeasureTheory Filter
open scoped Topology

variable {a b : ℝ} {P Q D φ : ℝ → ℝ}

/-- Jedna składowa pełnego wzoru z wyrazem brzegowym. -/
theorem parts_scalar (hab : a ≤ b) (hp : ContinuousOn P (Icc a b))
    (hq : ContinuousOn Q (Icc a b)) (hd : ContinuousOn D (Icc a b))
    (hpd : ∀ r ∈ Ioo a b, HasDerivAt P (D r) r) (hv : C1 a b φ) :
    (∫ r in a..b, Q r * φ r + P r * deriv φ r) =
      P b * φ b - P a * φ a + ∫ r in a..b, (Q r - D r) * φ r := by
  have he : (∫ r in a..b, D r * φ r + P r * deriv φ r) = P b * φ b - P a * φ a := by
    refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt ?_ ?_ ?_ ?_
      (hd.intervalIntegrable_of_Icc hab) (hv.contDeriv.intervalIntegrable_of_Icc hab)
    · rwa [uIcc_of_le hab]
    · rw [uIcc_of_le hab]
      exact hv.cont
    · rwa [min_eq_left hab, max_eq_right hab]
    · rw [min_eq_left hab, max_eq_right hab]
      exact fun r hr => (hv.diff r (mem_Icc_of_Ioo hr)).hasDerivAt
  have h₁ : IntervalIntegrable (fun r => D r * φ r + P r * deriv φ r) volume a b :=
    ((hd.mul hv.cont).add (hp.mul hv.contDeriv)).intervalIntegrable_of_Icc hab
  have h₂ : IntervalIntegrable (fun r => (Q r - D r) * φ r) volume a b :=
    ((hq.sub hd).mul hv.cont).intervalIntegrable_of_Icc hab
  rw [← he, ← intervalIntegral.integral_add h₁ h₂]
  exact intervalIntegral.integral_congr fun _ _ => by ring

/-- Słabe równanie dla jednej zmiennej. -/
def WeakEL (a b : ℝ) (P Q : ℝ → ℝ) : Prop :=
  ∀ φ, C1 a b φ → φ a = 0 → φ b = 0 →
    (∫ r in a..b, Q r * φ r + P r * deriv φ r) = 0

theorem weak_of_derivative (hab : a ≤ b) (hp : ContinuousOn P (Icc a b))
    (hq : ContinuousOn Q (Icc a b)) (hd : ∀ r ∈ Ioo a b, HasDerivAt P (Q r) r) :
    WeakEL a b P Q := by
  intro φ hv h₁ h₂
  rw [parts_scalar hab hp hq hq hd hv]
  simp [h₁, h₂]

theorem primitive_derivative {g : ℝ → ℝ} (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun r => ∫ t in a..r, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

/-- Przedłużenie stałe poza odcinkiem pozwala zastosować FTC także na jego końcach. -/
theorem exists_primitive (hab : a ≤ b) (hq : ContinuousOn Q (Icc a b)) :
    ∃ U, ContinuousOn U (Icc a b) ∧ ∀ r ∈ Icc a b, HasDerivAt U (Q r) r := by
  let c : ℝ → ℝ := fun r => max a (min r b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hg : Continuous (Q ∘ c) := hq.comp_continuous hc
    (fun r => ⟨le_max_left _ _, max_le hab (min_le_right r b)⟩)
  let U := fun r => ∫ t in a..r, (Q ∘ c) t
  have hd : ∀ r ∈ Icc a b, HasDerivAt U (Q r) r := by
    intro r hr
    refine (primitive_derivative hg a r).congr_deriv ?_
    simp only [Function.comp_apply, c, min_eq_left hr.2, max_eq_right hr.1]
  exact ⟨U, fun r hr => (hd r hr).continuousAt.continuousWithinAt, hd⟩

def average (a b : ℝ) (g : ℝ → ℝ) : ℝ := (∫ r in a..b, g r) / (b - a)

/-- Każda ciągła funkcja po odjęciu średniej jest pochodną wariacji
o zerowych wartościach brzegowych. -/
theorem centered_test (hab : a < b) (hφ : Continuous φ) :
    ∃ v, C1 a b v ∧ v a = 0 ∧ v b = 0 ∧ deriv v = fun r => φ r - average a b φ := by
  let k := average a b φ
  let v : ℝ → ℝ := fun r => ∫ t in a..r, φ t - k
  have hc : Continuous (fun t => φ t - k) := hφ.sub continuous_const
  have hd : ∀ r, HasDerivAt v (φ r - k) r := primitive_derivative hc a
  refine ⟨v, C1.of_contDiff (contDiff_one_iff_deriv.mpr
    ⟨fun r => (hd r).differentiableAt, by rw [deriv_eq hd]; exact hc⟩),
    by simp [v], ?_, deriv_eq hd⟩
  unfold v k average
  rw [intervalIntegral.integral_sub (hφ.intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ (sub_pos.mpr hab).ne',
    sub_self]

theorem constant_of_derivative_tests {g : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b))
    (h : ∀ v, C1 a b v → v a = 0 → v b = 0 → (∫ r in a..b, g r * deriv v r) = 0) :
    ∀ x ∈ Icc a b, g x = average a b g := by
  have hc : ContinuousOn (fun r => g r - average a b g) (Icc a b) :=
    hg.sub continuousOn_const
  suffices hh : ∀ φ, Test a b φ → (∫ r in a..b, (g r - average a b g) * φ r) = 0 from
    fun _ hx => sub_eq_zero.mp (fundamental_lemma hab hc hh _ hx)
  intro φ hφ
  have hcont := hφ.1.continuous
  obtain ⟨v, hv, hva, hvb, hd⟩ := centered_test hab hcont
  have he := h v hv hva hvb
  have hmul : IntervalIntegrable (fun r => g r * φ r) volume a b :=
    (hg.mul hcont.continuousOn).intervalIntegrable_of_Icc hab.le
  have hleft := (hg.intervalIntegrable_of_Icc hab.le (μ := volume)).mul_const (average a b φ)
  have hright := (hcont.intervalIntegrable a b (μ := volume)).const_mul (average a b g)
  rw [hd] at he
  simp only [mul_sub] at he
  rw [intervalIntegral.integral_sub hmul hleft, intervalIntegral.integral_mul_const] at he
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub hmul hright, intervalIntegral.integral_const_mul,
    sub_eq_zero.mp he]
  unfold average
  ring

theorem derivative_of_weak (hab : a < b) (hp : ContinuousOn P (Icc a b))
    (hq : ContinuousOn Q (Icc a b)) (hw : WeakEL a b P Q) :
    ∀ r ∈ Ioo a b, HasDerivAt P (Q r) r := by
  obtain ⟨U, hu, hd⟩ := exists_primitive hab.le hq
  have hwU := weak_of_derivative hab.le hu hq (fun r hr => hd r (mem_Icc_of_Ioo hr))
  let g : ℝ → ℝ := fun r => P r - U r
  have hc : ContinuousOn g (Icc a b) := hp.sub hu
  have hg : ∀ v, C1 a b v → v a = 0 → v b = 0 → (∫ r in a..b, g r * deriv v r) = 0 := by
    intro v hv ha hb
    have h₁ : IntervalIntegrable (fun r => Q r * v r + P r * deriv v r) volume a b :=
      ((hq.mul hv.cont).add (hp.mul hv.contDeriv)).intervalIntegrable_of_Icc hab.le
    have h₂ : IntervalIntegrable (fun r => Q r * v r + U r * deriv v r) volume a b :=
      ((hq.mul hv.cont).add (hu.mul hv.contDeriv)).intervalIntegrable_of_Icc hab.le
    calc
      _ = ∫ r in a..b, (Q r * v r + P r * deriv v r) - (Q r * v r + U r * deriv v r) :=
        intervalIntegral.integral_congr fun _ _ => by unfold g; ring
      _ = 0 := by rw [intervalIntegral.integral_sub h₁ h₂, hw v hv ha hb, hwU v hv ha hb, sub_self]
  have hconst := constant_of_derivative_tests hab hc hg
  intro x hx
  refine ((hd x (mem_Icc_of_Ioo hx)).add_const (average a b g)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with r hr
  exact (sub_eq_iff_eq_add'.mp (hconst r hr))

theorem weak_iff_derivative (hab : a < b) (hp : ContinuousOn P (Icc a b))
    (hq : ContinuousOn Q (Icc a b)) :
    WeakEL a b P Q ↔ ∀ r ∈ Ioo a b, HasDerivAt P (Q r) r :=
  ⟨derivative_of_weak hab hp hq, weak_of_derivative hab.le hp hq⟩

end SeedCore.V5.B4EY
