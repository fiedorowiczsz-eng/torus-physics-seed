import SeedCore.V5.Optics.B5ShapiroCell

/-!
Rezonans trzech komórek w otwartym paśmie. Zmienna n jest pełnym
współczynnikiem izotropowym. Liczymy amplitudę oraz jej pochodną
z macierzy przenoszenia, także gdy wypadkowe odbicie jest zerowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real ComplexConjugate Filter Topology

def tripleA (n w : ℝ) : ℂ := (scatter w (List.replicate 3 (n, n))).1

def traceCell (n w : ℝ) : ℂ := 2 - (n : ℂ) ^ 2 * (w : ℂ) ^ 2

set_option maxHeartbeats 600000 in
theorem tripleA_eq {w : ℝ} (hw : OpenBand w) (n : ℝ) :
    tripleA n w = (traceCell n w ^ 2 - 1) * (scatter w [(n, n)]).1 - traceCell n w := by
  let u := ((1 : ℂ), unitFlux w)
  have he : run w (List.replicate 3 (n, n)) u =
      combine (traceCell n w ^ 2 - 1) (-traceCell n w) (run w [(n, n)] u) u := by
    apply Prod.ext <;> simp only [run, List.replicate_succ, List.replicate_zero, List.map_cons,
      List.map_nil, march, cell, combine, traceCell] <;> ring
  unfold u at he
  rw [tripleA, scatter, he, scatter]
  generalize run w [(n, n)] (1, unitFlux w) = a
  simp only [amplitudes, combine]
  have hn := hw.gap
  field_simp
  ring

theorem triple_resonance (n : ℝ) (hr : (2 - n ^ 2) ^ 2 = 1) :
    tripleA n 1 = -(2 - (n : ℂ) ^ 2) ∧
    HasDerivAt (tripleA n)
      (-4 * (n : ℂ) ^ 2 * (2 - (n : ℂ) ^ 2) * (scatter 1 [(n, n)]).1 + 2 * (n : ℂ) ^ 2) 1 := by
  have hw : OpenBand 1 := ⟨one_ne_zero, by norm_num⟩
  have he : (2 - (n : ℂ) ^ 2) ^ 2 = 1 := by exact_mod_cast hr
  have hz : traceCell n 1 = 2 - (n : ℂ) ^ 2 := by simp [traceCell]
  have hv : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).ofReal_comp
  have ht : HasDerivAt (traceCell n) (-2 * (n : ℂ) ^ 2) 1 := by
    refine (((hv.pow 2).const_mul ((n : ℂ) ^ 2)).const_sub 2).congr_deriv ?_
    norm_num
    ring
  have hs := (cellJet_represents (w := 1) one_ne_zero (by simp) n).first
  have hh := ((((ht.pow 2).sub_const 1).mul hs).sub ht)
  constructor
  · rw [tripleA_eq hw, hz, he]
    ring
  · refine (hh.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.pow_apply, hz, he, sub_self, zero_mul]
      push_cast
      ring
    · exact hw.near.mono (fun _ hu => tripleA_eq hu n)

private theorem c_one : clockCos 1 1 = √3 / 2 := by
  rw [clockCos_eq, show (1 : ℝ) - (1 * 1 / 2) ^ 2 = 3 / 2 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem single_one :
    (scatter 1 [(1, 1)]).1 = 1 / 2 + Complex.I * ((√3 : ℝ) : ℂ) / 2 := by
  rw [scatter_unit ⟨one_ne_zero, by norm_num⟩]
  simp [freeFactor, unitFlux, c_one, map_ofNat]
  ring

private theorem single_three :
    (scatter 1 [(√3, √3)]).1 =
      -1 / 2 + Complex.I * (2 - ((√3 : ℝ) : ℂ) / 2) := by
  have hw : OpenBand 1 := ⟨one_ne_zero, by norm_num⟩
  let u := ((√3 : ℝ) : ℂ)
  have hu : u ^ 2 = 3 := by unfold u; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  change (unitFlux 1 - u * (↑(1 : ℝ) : ℂ) ^ 2 * 1 -
    conj (unitFlux 1) * (1 + u * (unitFlux 1 - u * (↑(1 : ℝ) : ℂ) ^ 2 * 1))) /
      (unitFlux 1 - conj (unitFlux 1)) = _
  rw [div_eq_iff hw.gap]
  simp only [unitFlux, Complex.ofReal_one, c_one, Complex.ofReal_div, Complex.ofReal_ofNat,
    map_add, map_mul, map_pow, map_div₀, map_ofNat, map_one, Complex.conj_I, Complex.conj_ofReal]
  change (1 ^ 2 / 2 + Complex.I * 1 * (u / 2) - u * 1 ^ 2 * 1 -
    (1 ^ 2 / 2 + -Complex.I * 1 * (u / 2)) *
    (1 + u * (1 ^ 2 / 2 + Complex.I * 1 * (u / 2) - u * 1 ^ 2 * 1))) =
    (-1 / 2 + Complex.I * (2 - u / 2)) *
    (1 ^ 2 / 2 + Complex.I * 1 * (u / 2) - (1 ^ 2 / 2 + -Complex.I * 1 * (u / 2)))
  linear_combination (u ^ 3 / 4 - 2 * u + u ^ 2 / 2) * Complex.I_sq +
    (-Complex.I * u / 2 - u / 4) * hu

theorem triple_vacuum :
    tripleA 1 1 = -1 ∧ HasDerivAt (tripleA 1) (-2 * Complex.I * ((√3 : ℝ) : ℂ)) 1 := by
  have h := triple_resonance 1 (by norm_num)
  rw [single_one] at h
  rw [Complex.ofReal_one] at h
  exact ⟨h.1.trans (by norm_num), h.2.congr_deriv (by ring)⟩

theorem triple_medium :
    tripleA (√3) 1 = 1 ∧
    HasDerivAt (tripleA (√3)) (Complex.I * (24 - 6 * ((√3 : ℝ) : ℂ))) 1 := by
  have hu : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h := triple_resonance (√3) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  rw [hu, single_three] at h
  exact ⟨h.1.trans (by norm_num), h.2.congr_deriv (by ring)⟩

end SeedCore.V5.B5Shapiro
