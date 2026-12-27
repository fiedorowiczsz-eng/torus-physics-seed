import SeedCore.V5.Optics.B5ShapiroResonance
import SeedCore.V5.Optics.B5ShapiroCentered
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
Rzeczywisty przykład skoku argumentu głównego w otwartym paśmie.
Trzy komórki n = √3 mają przy w = 1 pełną transmisję, lecz faza
względna wynosi π. Pochodna fazy lokalnej jest dodatnia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real ComplexConjugate Filter Topology

theorem arg_cut_jump {f : ℝ → ℂ} {w d : ℝ} (hv : f w = -1) (hd : 0 < d)
    (hf : HasDerivAt f (-Complex.I * (d : ℂ)) w) :
    ¬ ContinuousAt (fun u => Complex.arg (f u)) w := by
  intro hc
  have him : HasDerivAt (fun u => (f u).im) (-d) w := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt w hf
  have hp : ∀ᶠ u in 𝓝 w, 0 < Complex.arg (f u) :=
    continuousAt_const.eventually_lt hc (by rw [hv, Complex.arg_neg_one]; exact Real.pi_pos)
  have he : ∀ᶠ u in 𝓝[>] w, slope (fun u => (f u).im) w u < 0 :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp him).2.eventually (gt_mem_nhds (neg_neg_of_pos hd))
  have hr : ∀ᶠ u in 𝓝[>] w, w < u := self_mem_nhdsWithin
  obtain ⟨u, hu, hl, hh⟩ := (hr.and (he.and (nhdsWithin_le_nhds hp))).exists
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hu), hv] at hl
  have hn : (f u).im < 0 := by simpa using hl
  exact (Complex.arg_neg_iff.mpr hn).not_ge hh.le

def cutRatio (w : ℝ) : ℂ :=
  measuredRatio 9 (1 / 2) 2 2 (List.replicate 3 (√3, √3)) w

theorem cutRatio_eq {w : ℝ} (hw : OpenBand w) (ht : |1 / 2 * w / 2| < 1) :
    cutRatio w = conj (tripleA 1 w) / conj (tripleA (√3) w) := by
  have h (n : ℝ) (hn : 0 < n) :
      observedT 9 (1 / 2) 2 2 (List.replicate 3 (n, n)) w = (conj (tripleA n w))⁻¹ := by
    have hu : ∀ z ∈ List.replicate 3 (n, n), 0 < z.1 ∧ 0 < z.2 := by
      intro z hz
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hz
      exact ⟨hn, hn⟩
    rw [observedT, measuredScatter_eq hw ht hu 2 2 (by simp) (by simp)]
    rfl
  rw [cutRatio, measuredRatio, List.length_replicate, h (√3) (by positivity), h 1 zero_lt_one,
    inv_div_inv]

theorem cutRatio_value : cutRatio 1 = -1 := by
  rw [cutRatio_eq ⟨one_ne_zero, by norm_num⟩ (by norm_num), triple_vacuum.1, triple_medium.1]
  simp

theorem cutRatio_derivative :
    HasDerivAt cutRatio (-Complex.I * ((24 - 8 * √3 : ℝ) : ℂ)) 1 := by
  have hz : conj (tripleA (√3) 1) ≠ 0 := by simp [triple_medium.1]
  have h := (conj_derivative triple_vacuum.2).div (conj_derivative triple_medium.2) hz
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp [triple_vacuum.1, triple_medium.1, map_ofNat]
    ring
  · have hc : ContinuousAt (fun u : ℝ => |1 / 2 * u / 2|) 1 := by fun_prop
    have hw : OpenBand 1 := ⟨one_ne_zero, by norm_num⟩
    filter_upwards [hw.near, hc.eventually_lt continuousAt_const
      (show |1 / 2 * (1 : ℝ) / 2| < 1 by norm_num)] with u hu ht
    exact cutRatio_eq hu ht

/-- Dwa czujniki po dwóch krokach na torusie o okresie dziewięć.
Zerowa wartość operatora deriv przy nieciągłości nie jest czasem grupowym. -/
theorem cut_readout :
    cutRatio 1 = -1 ∧ 0 < 24 - 8 * √3 ∧
    HasDerivAt (centeredPhase cutRatio 1) (24 - 8 * √3) 1 ∧
    ¬ ContinuousAt (fun w => Complex.arg (cutRatio w)) 1 ∧
    deriv (fun w => Complex.arg (cutRatio w)) 1 = 0 := by
  have hd : 0 < 24 - 8 * √3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hn := arg_cut_jump cutRatio_value hd cutRatio_derivative
  refine ⟨cutRatio_value, hd, ?_, hn, deriv_zero_of_not_differentiableAt
    (fun h => hn h.continuousAt)⟩
  refine (centered_slope cutRatio_derivative (by rw [cutRatio_value]; norm_num)).congr_deriv ?_
  simp [cutRatio_value]

end SeedCore.V5.B5Shapiro
