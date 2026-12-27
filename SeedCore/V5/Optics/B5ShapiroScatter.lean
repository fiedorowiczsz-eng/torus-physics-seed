import SeedCore.V5.Optics.B5ShapiroPorts

/-!
Transmitancja skończonego stosu pomiędzy dwiema próżniami. Współczynniki
są wyliczone z propagacji komórka po komórce. Wyznacznik gwarantuje
rozwiązywalność problemu brzegowego nawet przy wewnętrznych odbiciach.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open ComplexConjugate

/-- Pierwsza kolumna macierzy przenoszenia w bazie fal w prawo i w lewo. -/
def scatter (w : ℝ) (L : List (ℝ × ℝ)) : ℂ × ℂ :=
  amplitudes w (run w L (1, unitFlux w))

def transmission (w : ℝ) (L : List (ℝ × ℝ)) : ℂ := (conj (scatter w L).1)⁻¹

def reflection (w : ℝ) (L : List (ℝ × ℝ)) : ℂ := -(scatter w L).2 / conj (scatter w L).1

variable {w : ℝ}

theorem scatter_ports (hw : OpenBand w) (L : List (ℝ × ℝ)) :
    run w L (1, unitFlux w) = ports w (scatter w L).1 (scatter w L).2 :=
  (ports_amplitudes hw _).symm

theorem run_ports (hw : OpenBand w) (L : List (ℝ × ℝ)) (a b : ℂ) :
    run w L (ports w a b) = ports w
      (a * (scatter w L).1 + b * conj (scatter w L).2)
      (a * (scatter w L).2 + b * conj (scatter w L).1) := by
  rw [ports_combine w a b, run_combine, run_conj, scatter_ports hw L]
  apply Prod.ext <;> simp only [ports, combine, cc, map_add, map_mul, starRingEnd_self_apply] <;> ring

theorem scatter_append (hw : OpenBand w) (L R : List (ℝ × ℝ)) :
    scatter w (L ++ R) =
      ((scatter w L).1 * (scatter w R).1 + (scatter w L).2 * conj (scatter w R).2,
       (scatter w L).1 * (scatter w R).2 + (scatter w L).2 * conj (scatter w R).1) := by
  rw [scatter, run_append, scatter_ports hw L, run_ports hw, amplitudes_ports hw]

theorem scatter_nil (hw : OpenBand w) : scatter w [] = (1, 0) := by
  change amplitudes w (1, unitFlux w) = _
  simpa only [ports, add_zero, mul_one, mul_zero] using amplitudes_ports hw 1 0

theorem scatter_unit (hw : OpenBand w) : scatter w [(1, 1)] = (freeFactor w, 0) := by
  change amplitudes w (cell (w : ℂ) ((1 : ℝ) : ℂ) ((1 : ℝ) : ℂ) (1, unitFlux w)) = _
  rw [Complex.ofReal_one, free_cell hw, amplitudes_ports hw]

theorem scatter_vacuum (hw : OpenBand w) (j : ℕ) :
    scatter w (List.replicate j (1, 1)) = (freeFactor w ^ j, 0) := by
  induction j with
  | zero => simpa only [pow_zero, List.replicate_zero] using scatter_nil hw
  | succ j ih =>
    rw [List.replicate_succ, ← List.singleton_append, scatter_append hw, scatter_unit hw, ih]
    simp only [pow_succ', map_zero, zero_mul, mul_zero, add_zero]

set_option maxHeartbeats 600000 in
theorem scatter_det (hw : OpenBand w) (L : List (ℝ × ℝ)) :
    (scatter w L).1 * conj (scatter w L).1 - (scatter w L).2 * conj (scatter w L).2 = 1 := by
  have ha (a b : ℂ) : wedge (ports w a b) (cc (ports w a b)) =
      (conj (unitFlux w) - unitFlux w) * (a * conj a - b * conj b) := by
    simp only [wedge, ports, cc, map_add, map_mul, starRingEnd_self_apply]
    ring
  have h : wedge (run w L (1, unitFlux w)) (run w L (cc (1, unitFlux w))) =
      wedge (1, unitFlux w) (cc (1, unitFlux w)) := by
    unfold run
    apply march_wedge
  rw [run_conj, scatter_ports hw, ha] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hw.gap)))
  rw [h, mul_one]
  simp [wedge, cc]

theorem scatter_first_ne (hw : OpenBand w) (L : List (ℝ × ℝ)) : (scatter w L).1 ≠ 0 := by
  intro hz
  have hd := scatter_det hw L
  rw [hz, zero_mul, zero_sub, Complex.mul_conj] at hd
  have hh := congrArg Complex.re hd
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hh
  linarith [Complex.normSq_nonneg (scatter w L).2]

theorem scatter_second_eq_zero_iff (hw : OpenBand w) (L : List (ℝ × ℝ)) :
    reflection w L = 0 ↔ (scatter w L).2 = 0 := by
  simp [reflection, div_eq_zero_iff, scatter_first_ne hw L]

/-- Fala jednostkowa z lewej, brak fali wpadającej z prawej.
Ten warunek jednoznacznie ustala amplitudy odbicia i transmisji. -/
theorem scattering_iff (hw : OpenBand w) (L : List (ℝ × ℝ)) (r t : ℂ) :
    run w L (ports w 1 r) = ports w t 0 ↔ r = reflection w L ∧ t = transmission w L := by
  have hn : conj (scatter w L).1 ≠ 0 := by
    simpa using scatter_first_ne hw L
  have hr : (scatter w L).2 + reflection w L * conj (scatter w L).1 = 0 := by
    rw [reflection, div_mul_cancel₀ _ hn, add_neg_cancel]
  have ht : (scatter w L).1 + reflection w L * conj (scatter w L).2 = transmission w L := by
    rw [reflection, transmission]
    apply mul_right_cancel₀ hn
    rw [inv_mul_cancel₀ hn, add_mul, mul_right_comm _ (conj (scatter w L).2),
      div_mul_cancel₀ _ hn, neg_mul, ← sub_eq_add_neg, scatter_det hw]
  rw [run_ports hw, one_mul, one_mul]
  constructor
  · intro hm
    have hh := congrArg (amplitudes w) hm
    rw [amplitudes_ports hw, amplitudes_ports hw] at hh
    have he : r = reflection w L := mul_right_cancel₀ hn
      (add_left_cancel ((congrArg Prod.snd hh).trans hr.symm))
    refine ⟨he, ?_⟩
    rw [he] at hh
    exact (congrArg Prod.fst hh).symm.trans ht
  · rintro ⟨rfl, rfl⟩
    rw [ht, hr]

/-- Jedna izotropowa komórka o innym współczynniku od razu odbija.
Ciągłe dopasowanie impedancji nie wystarcza dla tych wag na kracie. -/
theorem one_layer_reflects (hw : OpenBand w) {ν : ℝ} (hn : ν ≠ 0) (hn1 : ν ≠ 1) :
    reflection w [(ν, ν)] ≠ 0 := by
  intro hz
  have hs := (scatter_second_eq_zero_iff hw _).mp hz
  have he := scatter_ports hw [(ν, ν)]
  rw [hs] at he
  have hmatch := congrArg (fun u : ℂ × ℂ => u.2 - unitFlux w * u.1) he
  change (cell (w : ℂ) ν ν (1, unitFlux w)).2 -
    unitFlux w * (cell (w : ℂ) ν ν (1, unitFlux w)).1 = _ at hmatch
  simp only [ports, cell, mul_one, mul_zero, add_zero, sub_self] at hmatch
  have hfactor : (ν : ℂ) * ((ν : ℂ) - 1) * (w : ℂ) ^ 2 * unitFlux w = 0 := by
    linear_combination hmatch + (ν : ℂ) * unitFlux w * unitFlux_sum w - (ν : ℂ) * hw.prod
  have ha : unitFlux w ≠ 0 := by
    intro h
    have hp := hw.prod
    rw [h, zero_mul] at hp
    exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hw.active)) hp.symm
  have hv : (ν : ℂ) - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hn1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) hv)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hw.active))) ha hfactor

end SeedCore.V5.B5Shapiro
