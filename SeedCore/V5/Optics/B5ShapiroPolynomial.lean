import SeedCore.V5.Optics.B5ShapiroWave
import SeedCore.V5.Optics.B5ShapiroInterior
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
Postać domknięta ewolucji z dowolnymi rzeczywistymi amplitudami A i E.
Wielomiany Czebyszewa pozwalają uniknąć dzielenia przez cosinus połowy
fazy. Nie ma ograniczenia na krok czasu ani wyłączenia częstości zerowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Polynomial Polynomial.Chebyshev
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice

def coefficients (c : ℝ) (j : ℕ) : ℝ × ℝ :=
  ((T ℝ j).eval c, (U ℝ ((j : ℤ) - 1)).eval c)

theorem coefficients_zero (c : ℝ) : coefficients c 0 = (1, 0) := by
  simp [coefficients]

theorem coefficients_succ (c : ℝ) (j : ℕ) :
    let a := coefficients c j
    coefficients c (j + 1) = (c * a.1 + (c ^ 2 - 1) * a.2, a.1 + c * a.2) := by
  dsimp only [coefficients]
  simp only [Nat.cast_add, Nat.cast_one, T_eq_U_sub_X_mul_U, add_sub_cancel_right,
    U_add_one, eval_sub, eval_mul, eval_X, eval_ofNat]
  apply Prod.ext <;> dsimp only <;> ring

/-- Krok amplitud dla wartości własnej `value` operatora przestrzennego. -/
def amplitudeStep (dt value : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  let c := 1 - dt ^ 2 * value / 2
  let b := -dt * (1 - dt ^ 2 * value / 4)
  (c * u.1 + b * u.2, dt * value * u.1 + c * u.2)

def amplitudesAt (dt value : ℝ) (u : ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  let c := 1 - dt ^ 2 * value / 2
  let b := -dt * (1 - dt ^ 2 * value / 4)
  let a := coefficients c j
  (a.1 * u.1 + a.2 * b * u.2, a.1 * u.2 + a.2 * (dt * value) * u.1)

theorem amplitudesAt_zero (dt value : ℝ) (u : ℝ × ℝ) : amplitudesAt dt value u 0 = u := by
  simp [amplitudesAt, coefficients_zero]

theorem amplitudesAt_succ (dt value : ℝ) (u : ℝ × ℝ) (j : ℕ) :
    amplitudesAt dt value u (j + 1) = amplitudeStep dt value (amplitudesAt dt value u j) := by
  simp only [amplitudesAt, amplitudeStep, coefficients_succ]
  apply Prod.ext <;> dsimp only <;> ring

variable {N : ℕ} [NeZero N] {e p f : Row N}

def modeData (f : Row N) (u : ℝ × ℝ) : Row N × Row N :=
  (fun i => u.1 * f i, fun i => u.2 * f i)

theorem modeData_step {value : ℝ} (hf : ∀ i, rowForce e p f i = value * f i)
    (dt : ℝ) (u : ℝ × ℝ) :
    rowStep dt e p (modeData f u) = modeData f (amplitudeStep dt value u) := by
  have hh (i : Fin N) :
      rowForce e p (fun r => u.1 * f r - dt / 2 * (u.2 * f r)) i =
        value * (u.1 * f i - dt / 2 * (u.2 * f i)) := by
    have he : (fun r => u.1 * f r - dt / 2 * (u.2 * f r)) =
        fun r => u.1 * f r + (-dt / 2 * u.2) * f r := by funext r; ring
    rw [he, rowForce_linear, hf]
    ring
  apply Prod.ext <;> funext i <;> simp only [rowStep, modeData, amplitudeStep, hh] <;> ring

theorem modeData_iter {value : ℝ} (hf : ∀ i, rowForce e p f i = value * f i)
    (dt : ℝ) (u : ℝ × ℝ) (j : ℕ) :
    (rowStep dt e p)^[j] (modeData f u) = modeData f (amplitudesAt dt value u j) := by
  induction j with
  | zero => rw [amplitudesAt_zero, Function.iterate_zero_apply]
  | succ j ih => rw [Function.iterate_succ_apply', ih, modeData_step hf, amplitudesAt_succ]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d b : Fin 3}
    {ne : LinkArray n} {np : PlaqWeight n}

/-- Dowolne dwie kwadratury i dowolne dane amplitudowe na wybranym modzie.
W szczególności dostępne są niezależne fazy przestrzenne obu składowych.
Wzór obowiązuje również wtedy, gdy rzeczywista faza kroku nie istnieje. -/
theorem carrier_polynomial_iter {ε μ ν : ℝ}
    (h : d ≠ b) (hs : Stratified d b (fun _ => ε) (fun _ => μ) ne np)
    (hν : ε * μ = ν ^ 2) (m : ℤ) (dt φ ψ : ℝ) (u v : ℝ × ℝ) (j : ℕ) :
    let k := waveNumber (n d) m
    let value := omega ν k ^ 2
    let S := fun χ a => liftState (n := n) d b (modeData (carrier k χ) a)
    (opticalYeeStep dt ne np)^[j] (S φ u + S ψ v) =
      S φ (amplitudesAt dt value u j) + S ψ (amplitudesAt dt value v j) := by
  dsimp only
  rw [yee_iter_add, layer_iter h hs, layer_iter h hs, modeData_iter (carrier_eigen hν m φ),
    modeData_iter (carrier_eigen hν m ψ)]

end SeedCore.V5.B5Shapiro
