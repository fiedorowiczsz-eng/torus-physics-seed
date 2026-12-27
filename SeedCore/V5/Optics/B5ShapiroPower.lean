import SeedCore.V5.Optics.B5ShapiroScatter

/-!
Testy fizyczne macierzy przenoszenia. Po obu stronach jest ten sam
ośrodek odniesienia, dlatego moce względne to kwadraty modułów amplitud.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open ComplexConjugate

variable {w : ℝ}

theorem scatter_normSq (hw : OpenBand w) (L : List (ℝ × ℝ)) :
    Complex.normSq (scatter w L).1 - Complex.normSq (scatter w L).2 = 1 := by
  have hd := scatter_det hw L
  rw [Complex.mul_conj, Complex.mul_conj] at hd
  exact_mod_cast hd

theorem scattering_power (hw : OpenBand w) (L : List (ℝ × ℝ)) :
    Complex.normSq (transmission w L) + Complex.normSq (reflection w L) = 1 := by
  rw [transmission, reflection, Complex.normSq_inv, Complex.normSq_div,
    Complex.normSq_neg, Complex.normSq_conj]
  have hn := (Complex.normSq_pos.mpr (scatter_first_ne hw L)).ne'
  rw [← one_div, ← add_div, div_eq_iff hn, one_mul]
  linarith [scatter_normSq hw L]

/-- Transmitancje dwóch odbijających stosów nie mnożą się.
Przy sklejeniu wchodzi dodatkowy składnik od odbić wewnętrznych. -/
theorem transmission_append_iff (hw : OpenBand w) (L R : List (ℝ × ℝ)) :
    transmission w (L ++ R) = transmission w L * transmission w R ↔
      reflection w L = 0 ∨ reflection w R = 0 := by
  rw [scatter_second_eq_zero_iff hw L, scatter_second_eq_zero_iff hw R,
    transmission, transmission, transmission, ← mul_inv, ← map_mul, inv_inj,
    (starRingEnd ℂ).injective.eq_iff, scatter_append hw]
  simp [mul_eq_zero]

theorem offdiag_single (hw : OpenBand w) (ν : ℝ) :
    (scatter w [(ν, ν)]).2 =
      -((ν : ℂ) * ((ν : ℂ) - 1) * (w : ℂ) ^ 2 * unitFlux w) /
        (unitFlux w - conj (unitFlux w)) := by
  have hm := congrArg (fun u : ℂ × ℂ => u.2 - unitFlux w * u.1) (scatter_ports hw [(ν, ν)])
  change (cell (w : ℂ) ν ν (1, unitFlux w)).2 -
    unitFlux w * (cell (w : ℂ) ν ν (1, unitFlux w)).1 = _ at hm
  simp only [ports, cell, mul_one] at hm
  rw [eq_div_iff hw.gap]
  linear_combination hm + (ν : ℂ) * unitFlux w * unitFlux_sum w - (ν : ℂ) * hw.prod

theorem offdiag_power (hw : OpenBand w) (ν : ℝ) :
    Complex.normSq (scatter w [(ν, ν)]).2 =
      (ν * (ν - 1) * w ^ 2) ^ 2 / (2 * clockCos 1 w) ^ 2 := by
  have hn : Complex.normSq (unitFlux w) = w ^ 2 := by
    have hh := hw.prod
    rw [Complex.mul_conj] at hh
    exact_mod_cast hh
  rw [offdiag_single hw, unitFlux_gap, Complex.normSq_div, Complex.normSq_neg,
    ← Complex.ofReal_one, ← Complex.ofReal_sub]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, Complex.normSq_ofNat,
    map_pow, hn]
  have hw' := hw.active
  have hc := (clockCos_pos hw.propagating).ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Jawna moc transmisji przez jedną izotropową warstwę. -/
theorem single_transmitted_power (hw : OpenBand w) (ν : ℝ) :
    Complex.normSq (transmission w [(ν, ν)]) =
      (2 * clockCos 1 w) ^ 2 /
        ((2 * clockCos 1 w) ^ 2 + (ν * (ν - 1) * w ^ 2) ^ 2) := by
  have hn := scatter_normSq hw [(ν, ν)]
  rw [offdiag_power hw] at hn
  have hc := clockCos_pos hw.propagating
  calc
    _ = (((2 * clockCos 1 w) ^ 2 + (ν * (ν - 1) * w ^ 2) ^ 2) /
        (2 * clockCos 1 w) ^ 2)⁻¹ := by
      rw [transmission, Complex.normSq_inv, Complex.normSq_conj, sub_eq_iff_eq_add.mp hn,
        add_div, div_self (by positivity), add_comm]
    _ = _ := by rw [inv_div]

end SeedCore.V5.B5Shapiro
