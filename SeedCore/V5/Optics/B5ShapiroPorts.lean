import SeedCore.V5.Optics.B5ShapiroTransfer
import SeedCore.V5.Optics.B5ShapiroSymbol

/-!
Dwa kierunki propagacji na brzegach skończonego stosu w próżni.
To zagadnienie z zadanymi falami wpadającymi, odrębne od warunku
periodycznego dla zamkniętego torusa. Wewnątrz działa ta sama komórka.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open ComplexConjugate

/-- Dwa kierunki są liniowo niezależne poza zerem i brzegiem pasma. -/
structure OpenBand (w : ℝ) : Prop where
  active : w ≠ 0
  propagating : |1 * w / 2| < 1

/-- Strumień po lewej na jednostkę amplitudy biegnącej w prawo. -/
def unitFlux (w : ℝ) : ℂ :=
  (w : ℂ) ^ 2 / 2 + Complex.I * w * (clockCos 1 w : ℂ)

def freeFactor (w : ℝ) : ℂ := 1 - conj (unitFlux w)

theorem unitFlux_sum (w : ℝ) :
    unitFlux w + conj (unitFlux w) = (w : ℂ) ^ 2 := by
  simp only [unitFlux, map_add, map_div₀, map_pow, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

theorem unitFlux_gap (w : ℝ) :
    unitFlux w - conj (unitFlux w) = 2 * Complex.I * w * (clockCos 1 w : ℂ) := by
  simp only [unitFlux, map_add, map_div₀, map_pow, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

variable {w : ℝ}

theorem OpenBand.gap (hw : OpenBand w) : unitFlux w - conj (unitFlux w) ≠ 0 := by
  rw [unitFlux_gap]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hw.active))
    (Complex.ofReal_ne_zero.mpr (clockCos_pos hw.propagating).ne')

theorem OpenBand.prod (hw : OpenBand w) :
    unitFlux w * conj (unitFlux w) = (w : ℂ) ^ 2 := by
  have hc : clockCos 1 w ^ 2 = 1 - (w / 2) ^ 2 := by
    unfold clockCos
    rw [Real.cos_sq', angle_dispersion hw.propagating.le, mul_one]
  have hz : (clockCos 1 w : ℂ) ^ 2 = 1 - ((w : ℂ) / 2) ^ 2 := by exact_mod_cast hc
  calc
    _ = (w : ℂ) ^ 4 / 4 - Complex.I ^ 2 * (w : ℂ) ^ 2 * (clockCos 1 w : ℂ) ^ 2 := by
      simp only [unitFlux, map_add, map_div₀, map_pow, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    _ = _ := by rw [Complex.I_sq, hz]; ring

theorem OpenBand.free_norm (hw : OpenBand w) :
    freeFactor w * conj (freeFactor w) = 1 := by
  simp only [freeFactor, map_sub, map_one, starRingEnd_self_apply]
  linear_combination hw.prod - unitFlux_sum w

theorem OpenBand.free_ne (hw : OpenBand w) : freeFactor w ≠ 0 :=
  left_ne_zero_of_mul_eq_one hw.free_norm

theorem freeFactor_wave {k : ℝ} (hc : 0 < Real.cos (k / 2)) :
    freeFactor (omega 1 k) = (Real.cos k : ℂ) + Complex.I * (Real.sin k : ℂ) := by
  have h1 : Real.cos k = 1 - 2 * Real.sin (k / 2) ^ 2 := by
    have hh := Real.cos_two_mul' (k / 2)
    rw [show 2 * (k / 2) = k by ring] at hh
    nlinarith [Real.sin_sq_add_cos_sq (k / 2)]
  have h2 : Real.sin k = 2 * Real.sin (k / 2) * Real.cos (k / 2) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (k / 2)
  rw [freeFactor, unitFlux, clockCos_vacuum hc, h1, h2]
  simp only [map_add, map_div₀, map_pow, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  unfold omega
  push_cast
  ring

/-- Rozszerzenie rzeczywistej macierzy przenoszenia na składowe zespolone. -/
def run (w : ℝ) (L : List (ℝ × ℝ)) (u : ℂ × ℂ) : ℂ × ℂ :=
  march (w : ℂ) (L.map fun z => ((z.1 : ℂ), (z.2 : ℂ))) u

def cc (u : ℂ × ℂ) : ℂ × ℂ := (conj u.1, conj u.2)

def combine (a b : ℂ) (u v : ℂ × ℂ) : ℂ × ℂ :=
  (a * u.1 + b * v.1, a * u.2 + b * v.2)

theorem run_cons (w ε μ : ℝ) (L : List (ℝ × ℝ)) (u : ℂ × ℂ) :
    run w ((ε, μ) :: L) u = run w L (cell (w : ℂ) ε μ u) := rfl

theorem run_append (w : ℝ) (L R : List (ℝ × ℝ)) (u : ℂ × ℂ) :
    run w (L ++ R) u = run w R (run w L u) := by
  rw [run, List.map_append, march_append]
  rfl

theorem run_conj (w : ℝ) (L : List (ℝ × ℝ)) (u : ℂ × ℂ) :
    run w L (cc u) = cc (run w L u) := by
  induction L generalizing u with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ε, μ⟩ := a
    have h : cell (w : ℂ) ε μ (cc u) = cc (cell (w : ℂ) ε μ u) := by simp [cell, cc]
    rw [run_cons, run_cons, h, ih]

theorem run_combine (w : ℝ) (L : List (ℝ × ℝ)) (a b : ℂ) (u v : ℂ × ℂ) :
    run w L (combine a b u v) = combine a b (run w L u) (run w L v) := by
  induction L generalizing u v with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨ε, μ⟩ := z
    have h : cell (w : ℂ) ε μ (combine a b u v) =
        combine a b (cell (w : ℂ) ε μ u) (cell (w : ℂ) ε μ v) := by
      apply Prod.ext <;> simp only [cell, combine] <;> ring
    rw [run_cons, run_cons, run_cons, h, ih]

/-- Współczynniki fal w prawo i w lewo przechodzą w amplitudę i strumień. -/
def ports (w : ℝ) (a b : ℂ) : ℂ × ℂ :=
  (a + b, unitFlux w * a + conj (unitFlux w) * b)

/-- Odwrócenie zmiany bazy w otwartym paśmie. -/
def amplitudes (w : ℝ) (u : ℂ × ℂ) : ℂ × ℂ :=
  let a := (u.2 - conj (unitFlux w) * u.1) / (unitFlux w - conj (unitFlux w))
  (a, u.1 - a)

theorem ports_amplitudes (hw : OpenBand w) (u : ℂ × ℂ) :
    ports w (amplitudes w u).1 (amplitudes w u).2 = u := by
  apply Prod.ext <;> simp only [ports, amplitudes]
  · ring
  · have hn := hw.gap
    field_simp
    ring

theorem amplitudes_ports (hw : OpenBand w) (a b : ℂ) :
    amplitudes w (ports w a b) = (a, b) := by
  have h : (unitFlux w * a + conj (unitFlux w) * b - conj (unitFlux w) * (a + b)) /
      (unitFlux w - conj (unitFlux w)) = a := by
    rw [div_eq_iff hw.gap]
    ring
  simp only [amplitudes, ports, h, add_sub_cancel_left]

theorem ports_combine (w : ℝ) (a b : ℂ) :
    ports w a b = combine a b (1, unitFlux w) (cc (1, unitFlux w)) := by
  simp [ports, combine, cc, mul_comm]

/-- Kierunek dodatni w próżni mnoży stan przez właściwy czynnik fazowy. -/
theorem free_cell (hw : OpenBand w) :
    cell (w : ℂ) 1 1 (1, unitFlux w) = ports w (freeFactor w) 0 := by
  apply Prod.ext <;> simp only [cell, ports, freeFactor, mul_one, one_mul, mul_zero, add_zero]
  · linear_combination unitFlux_sum w
  · linear_combination hw.prod

end SeedCore.V5.B5Shapiro
