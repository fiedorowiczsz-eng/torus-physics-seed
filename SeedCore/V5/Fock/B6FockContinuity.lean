import SeedCore.V5.Fock.B6FockBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# B6.3. Ciągłość operatora na danych istotnie ograniczonych

Wiersze mają jedną masę i są nieujemne. Minimum wiersza ruchomego
i wiersza ustalonego jest zdominowane przez ten drugi. To daje zbieżność
w L¹ pomimo ruchomej osobliwości i ciągłość całki we wszystkich punktach.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter Real
open scoped Topology

theorem chord_continuousAt {u v : S} (h : v ≠ u) :
    ContinuousAt (fun w => chord w v) u := by
  have hn : u.val ≠ v.val := fun e => h (Subtype.ext e.symm)
  have hc : Continuous (fun w : S => ‖w.val - v.val‖ ^ 2) := by fun_prop
  exact hc.continuousAt.inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))

theorem integral_chord_min (u : S) :
    Tendsto (fun w => ∫ v, min (chord w v) (chord u v) ∂surface)
      (𝓝 u) (𝓝 (2 * π ^ 2)) := by
  let f : S → S → ℝ := fun w v => min (chord w v) (chord u v)
  have hi (w : S) : Integrable (f w) surface := (integrable_chord w).inf (integrable_chord u)
  have hb (w v : S) : ‖f w v‖ ≤ chord u v := by
    have h₀ : 0 ≤ f w v := le_min (chord_nonneg _ _) (chord_nonneg _ _)
    rw [Real.norm_of_nonneg h₀]
    exact min_le_right _ _
  have hc : ∀ᵐ v ∂surface, Tendsto (fun w => f w v) (𝓝 u) (𝓝 (chord u v)) := by
    filter_upwards [ae_ne u] with v hv
    have h := (chord_continuousAt hv).tendsto.min (tendsto_const_nhds (x := chord u v))
    rw [min_self] at h
    exact h
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := surface)
    (F := f) (f := chord u) (chord u) (Eventually.of_forall (fun w => (hi w).aestronglyMeasurable))
    (Eventually.of_forall (fun w => ae_of_all _ (hb w))) (integrable_chord u) hc
  rw [integral_chord] at ht
  exact ht

theorem chord_difference (w u : S) :
    (∫ v, |chord w v - chord u v| ∂surface) =
      (2 * π ^ 2 + 2 * π ^ 2) - 2 * ∫ v, min (chord w v) (chord u v) ∂surface := by
  have h₁ := integrable_chord w
  have h₂ := integrable_chord u
  have h₁₂ : Integrable (fun v => chord w v + chord u v) surface := h₁.add h₂
  have h₃ : Integrable (fun v => min (chord w v) (chord u v)) surface := h₁.inf h₂
  calc
    _ = ∫ v, (chord w v + chord u v) - 2 * min (chord w v) (chord u v) ∂surface := by
      apply integral_congr_ae
      filter_upwards with v
      rcases le_total (chord w v) (chord u v) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    _ = _ := by
      rw [integral_sub h₁₂ (h₃.const_mul 2), integral_add h₁ h₂, integral_const_mul,
        integral_chord, integral_chord]

theorem chord_L1_continuous (u : S) :
    Tendsto (fun w => ∫ v, |chord w v - chord u v| ∂surface) (𝓝 u) (𝓝 0) := by
  simp_rw [chord_difference]
  have h := ((integral_chord_min u).const_mul 2).const_sub (2 * π ^ 2 + 2 * π ^ 2)
  rw [show (2 * π ^ 2 + 2 * π ^ 2) - 2 * (2 * π ^ 2) = 0 by ring] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Φ : S → E} {M : ℝ}

theorem sphereIntegral_diff_bound (hm : AEStronglyMeasurable Φ surface)
    (hb : ∀ᵐ v ∂surface, ‖Φ v‖ ≤ M) (w u : S) :
    ‖sphereIntegral Φ w - sphereIntegral Φ u‖ ≤
      (∫ v, |chord w v - chord u v| ∂surface) * M := by
  have hw := row_of_bound w hm hb
  have hu := row_of_bound u hm hb
  have hd := ((integrable_chord w).sub (integrable_chord u)).abs
  rw [sphereIntegral, sphereIntegral, ← integral_sub hw hu, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hw.sub hu).norm
    (hd.mul_const M) ?_)
  filter_upwards [hb] with v hv
  change ‖chord w v • Φ v - chord u v • Φ v‖ ≤ |chord w v - chord u v| * M
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

theorem continuous_sphereIntegral (hm : AEStronglyMeasurable Φ surface)
    (hb : ∀ᵐ v ∂surface, ‖Φ v‖ ≤ M) : Continuous (sphereIntegral Φ) := by
  refine continuous_iff_continuousAt.mpr fun u => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h := (chord_L1_continuous u).mul_const M
  rw [zero_mul] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun w => sphereIntegral_diff_bound hm hb w u) h

end SeedCore.V5.B6Fock
