import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Kwadrat kąta klasy sprzężoności

Zmienną jest w = 2 − Re tr P. Dla plakietki jednostkowej arccos nie ma
skończonej pochodnej w swoim argumencie. Stosujemy osobny dowód przez
ciągły czynnik sinc, obejmujący także krzywe wychodzące z jedynki.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open scoped Topology

/-- Kwadrat głównego kąta w zapisie przez wartość działania L3. -/
def squareAngle (w : ℝ) : ℝ := Real.arccos (1 - w / 2) ^ 2

theorem squareAngle_eval {θ : ℝ} (h : |θ| ≤ Real.pi) :
    squareAngle (2 * (1 - Real.cos θ)) = θ ^ 2 := by
  rw [squareAngle, show 1 - 2 * (1 - Real.cos θ) / 2 = Real.cos θ by ring,
    ← Real.cos_abs θ, Real.arccos_cos (abs_nonneg θ) h, sq_abs]

/-- Regularna tożsamość włącznie z θ=0. -/
theorem cos_sinc_identity (θ : ℝ) :
    2 * (1 - Real.cos θ) = θ ^ 2 * Real.sinc (θ / 2) ^ 2 := by
  by_cases h : θ = 0
  · simp [h]
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using
      Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [hc, Real.sinc_of_ne_zero (div_ne_zero h (by norm_num))]
  field_simp
  ring

theorem squareAngle_ratio {w : ℝ} (hw : |1 - w / 2| ≤ 1) :
    squareAngle w = w / Real.sinc (Real.arccos (1 - w / 2) / 2) ^ 2 := by
  let θ := Real.arccos (1 - w / 2)
  have hlo : 0 ≤ θ := Real.arccos_nonneg _
  have hhi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hθ : |θ / 2| < Real.pi := by
    rw [abs_of_nonneg (div_nonneg hlo (by norm_num))]
    linarith [Real.pi_pos]
  have hc : Real.cos θ = 1 - w / 2 := Real.cos_arccos (abs_le.mp hw).1 (abs_le.mp hw).2
  change θ ^ 2 = w / Real.sinc (θ / 2) ^ 2
  rw [eq_div_iff (pow_ne_zero _ (Real.sinc_pos hθ).ne'), ← cos_sinc_identity, hc]
  ring

/-- Zerowa pochodna pozostaje zerem po podzieleniu przez czynnik ciągły
niezerowy w punkcie, gdy licznik również znika. -/
theorem quotient_flat {f g : ℝ → ℝ} (h : HasDerivAt f 0 0) (h₀ : f 0 = 0)
    (hc : ContinuousAt g 0) (hg : g 0 ≠ 0) :
    HasDerivAt (fun t => f t / g t) 0 0 := by
  have he : slope (fun t => f t / g t) 0 = fun t => slope f 0 t / g t := by
    funext t
    rw [slope_def_field, slope_def_field, h₀, zero_div, sub_zero, sub_zero, sub_zero, div_right_comm]
  rw [hasDerivAt_iff_tendsto_slope, he]
  simpa only [zero_div] using!
    h.tendsto_slope.div (hc.tendsto.mono_left nhdsWithin_le_nhds) hg

theorem squareAngle_rate_zero {w : ℝ → ℝ} (hw : ∀ t, |1 - w t / 2| ≤ 1)
    (h₀ : w 0 = 0) (h : HasDerivAt w 0 0) :
    HasDerivAt (fun t => squareAngle (w t)) 0 0 := by
  let g := fun t => Real.sinc (Real.arccos (1 - w t / 2) / 2) ^ 2
  have hc : ContinuousAt g 0 := by
    have hh := h.continuousAt
    unfold g
    fun_prop
  have hg : g 0 ≠ 0 := by simp [g, h₀]
  simp only [squareAngle_ratio (hw _)]
  exact quotient_flat h h₀ hc hg

set_option maxHeartbeats 600000 in
theorem squareAngle_rate_pos {w : ℝ → ℝ} {θ d : ℝ} (hp : 0 < θ) (hlt : θ < Real.pi)
    (h₀ : w 0 = 2 * (1 - Real.cos θ)) (h : HasDerivAt w (2 * Real.sin θ * d) 0) :
    HasDerivAt (fun t => squareAngle (w t)) (2 * θ * d) 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hp hlt
  have he : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have ht := sq_pos_of_pos hs
  have hc : 1 - w 0 / 2 = Real.cos θ := by rw [h₀]; ring
  have h₁ : 1 - w 0 / 2 ≠ -1 := by rw [hc]; intro hx; rw [hx] at he; linarith
  have h₂ : 1 - w 0 / 2 ≠ 1 := by rw [hc]; intro hx; rw [hx] at he; linarith
  have ha : HasDerivAt (fun t => Real.arccos (1 - w t / 2)) d 0 := by
    refine ((Real.hasDerivAt_arccos h₁ h₂).comp 0 ((h.div_const 2).const_sub 1)).congr_deriv ?_
    rw [hc, he, Real.sqrt_sq hs.le]
    field_simp
  refine (ha.fun_pow 2).congr_deriv ?_
  simp only [hc, Real.arccos_cos hp.le hlt.le, Nat.cast_ofNat, Nat.reduceSub, pow_one]

/-- Wszystkie trzy przypadki, bez przedłużania wzoru na punkt cięcia. -/
theorem squareAngle_rate {w : ℝ → ℝ} {θ d : ℝ} (hlt : |θ| < Real.pi)
    (hw : ∀ t, |1 - w t / 2| ≤ 1) (h₀ : w 0 = 2 * (1 - Real.cos θ))
    (h : HasDerivAt w (2 * Real.sin θ * d) 0) :
    HasDerivAt (fun t => squareAngle (w t)) (2 * θ * d) 0 := by
  rcases lt_trichotomy θ 0 with hn | hz | hp
  · have h₀' : w 0 = 2 * (1 - Real.cos (-θ)) := by rwa [Real.cos_neg]
    have h' : HasDerivAt w (2 * Real.sin (-θ) * (-d)) 0 :=
      h.congr_deriv (by rw [Real.sin_neg]; ring)
    exact (squareAngle_rate_pos (neg_pos.mpr hn)
      (by linarith [(abs_lt.mp hlt).1]) h₀' h').congr_deriv (by ring)
  · subst θ
    simp only [Real.cos_zero, sub_self, mul_zero] at h₀
    simp only [Real.sin_zero, mul_zero, zero_mul] at h ⊢
    exact squareAngle_rate_zero hw h₀ h
  · exact squareAngle_rate_pos hp (abs_lt.mp hlt).2 h₀ h

end SeedCore.V5.B1Restrict
