import SeedCore.V5.Green.B8DeltaIntegerReflection
import SeedCore.V5.Green.B8DeltaIntegerLine
import SeedCore.V5.Green.B8DeltaIntegerSlope

/-!
Second differences of a coordinatewise even function are still even.
Summing the one-dimensional estimate along the three axes gives the
Euclidean square of the radius. Iterating gives the fourth power.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B8Delta

variable {f : Z3 → ℝ} {m : Z3} {B : ℝ}

theorem integerEven.curvature (hf : integerEven f) (b : Fin 3) :
    integerEven (integerCurvature b f) := by
  intro a m
  have hp := hf a (m + integerAxis b)
  have hn := hf a (m - integerAxis b)
  rw [integerFlip_add] at hp
  rw [integerFlip_sub] at hn
  rw [integerCurvature, integerCurvature, hf a m]
  by_cases hab : a = b
  · subst b
    rw [integerFlip_axis, ← sub_eq_add_neg] at hp
    rw [integerFlip_axis, sub_neg_eq_add] at hn
    rw [hp, hn, add_comm]
  · rw [integerFlip_other hab] at hp hn
    rw [hp, hn]

theorem integerEven.axis_gap (hf : integerEven f) (a : Fin 3)
    (hu : ∀ n : Z3, ‖integerPoint n‖ ≤ ‖integerPoint m‖ → |integerCurvature a f n| ≤ B) :
    |f m - f (Function.update m a 0)| ≤ B / 2 * (m a : ℝ) ^ 2 := by
  let g := fun z ↦ f (Function.update m a z)
  have hg (z : ℤ) : g (-z) = g z := by
    simpa only [integerFlip, Function.update_self, Function.update_idem, g] using
      hf a (Function.update m a z)
  have hb (z : ℤ) (hz : (z : ℝ) ^ 2 ≤ (m a : ℝ) ^ 2) :
      |g (z + 1) + g (z - 1) - 2 * g z| ≤ B := by
    have he := hu _ (integerPoint_update_le m a z hz)
    have h₁ : Function.update m a z + integerAxis a = Function.update m a (z + 1) := by
      funext b
      by_cases h : b = a <;> simp [integerAxis, h]
    have h₂ : Function.update m a z - integerAxis a = Function.update m a (z - 1) := by
      funext b
      by_cases h : b = a <;> simp [integerAxis, h]
    rw [integerCurvature, h₁, h₂] at he
    exact he
  simpa only [g, Function.update_eq_self] using evenLine_gap g hg (m a) B hb

theorem integerEven.gap (hf : integerEven f)
    (hu : ∀ a, ∀ n : Z3, ‖integerPoint n‖ ≤ ‖integerPoint m‖ → |integerCurvature a f n| ≤ B) :
    |f m - f 0| ≤ B / 2 * ‖integerPoint m‖ ^ 2 := by
  let v := Function.update m 0 0
  let w := Function.update v 1 0
  have hv : ‖integerPoint v‖ ≤ ‖integerPoint m‖ := integerPoint_clear_le _ _
  have hw : ‖integerPoint w‖ ≤ ‖integerPoint m‖ := (integerPoint_clear_le v 1).trans hv
  have he : Function.update w 2 0 = (0 : Z3) := by funext a; fin_cases a <;> simp [w, v]
  have h₀ : |f m - f v| ≤ B / 2 * (m 0 : ℝ) ^ 2 := hf.axis_gap 0 (hu 0)
  have h₁ := hf.axis_gap (m := v) 1 (fun n hn ↦ hu 1 n (hn.trans hv))
  have h₂ := hf.axis_gap (m := w) 2 (fun n hn ↦ hu 2 n (hn.trans hw))
  rw [he, show w 2 = m 2 by simp [w, v]] at h₂
  rw [show v 1 = m 1 by simp [v]] at h₁
  refine ((abs_sub_le (f m) (f v) (f 0)).trans
    (add_le_add h₀ ((abs_sub_le (f v) (f w) (f 0)).trans (add_le_add h₁ h₂)))).trans_eq ?_
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, integerPoint_apply]
  ring

theorem integerEven.quartic (hf : integerEven f)
    (h₀ : ∀ a, integerCurvature a f 0 = 0) (hb : 0 ≤ B)
    (hu : ∀ a b, ∀ n : Z3, ‖integerPoint n‖ ≤ ‖integerPoint m‖ →
      |integerCurvature b (integerCurvature a f) n| ≤ B) :
    |f m - f 0| ≤ B / 4 * ‖integerPoint m‖ ^ 4 := by
  have he (a : Fin 3) (n : Z3) (hn : ‖integerPoint n‖ ≤ ‖integerPoint m‖) :
      |integerCurvature a f n| ≤ B / 2 * ‖integerPoint m‖ ^ 2 := by
    have h := (hf.curvature a).gap (m := n) (fun b i hi ↦ hu a b i (hi.trans hn))
    rw [h₀, sub_zero] at h
    exact h.trans (by gcongr)
  exact (hf.gap he).trans_eq (by ring)

end SeedCore.V5.B8Delta
