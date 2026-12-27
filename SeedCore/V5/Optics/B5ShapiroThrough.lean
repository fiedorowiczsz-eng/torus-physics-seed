import SeedCore.V5.Optics.B5ShapiroInterior
import SeedCore.V5.Optics.B5ShapiroScatter

/-!
Powiązanie amplitud zespolonych zagadnienia transmisji z rzeczywistymi
danymi `opticalYeeStep`. Na torusie skończonym ograniczamy obserwacje
do obszaru, w którym nie działa jeszcze sztuczne sklejenie końców.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice

def realPair (u : ℂ × ℂ) : ℝ × ℝ := (u.1.re, u.2.re)
def imagPair (u : ℂ × ℂ) : ℝ × ℝ := (u.1.im, u.2.im)

theorem run_real (w : ℝ) (L : List (ℝ × ℝ)) (u : ℂ × ℂ) :
    realPair (run w L u) = march w L (realPair u) := by
  induction L generalizing u with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨ε, μ⟩ := z
    have hc : realPair (cell (w : ℂ) ε μ u) = cell w ε μ (realPair u) := by
      simp [realPair, cell, pow_two]
    rw [run_cons, ih, hc, march]

theorem run_imag (w : ℝ) (L : List (ℝ × ℝ)) (u : ℂ × ℂ) :
    imagPair (run w L u) = march w L (imagPair u) := by
  induction L generalizing u with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨ε, μ⟩ := z
    have hc : imagPair (cell (w : ℂ) ε μ u) = cell w ε μ (imagPair u) := by
      simp [imagPair, cell, pow_two]
    rw [run_cons, ih, hc, march]

variable {N : ℕ} [NeZero N]

/-- Dane początkowe z jednostkowej fali padającej i obliczonego odbicia. -/
def launched (dt w φ : ℝ) (e p : Row N) : Row N × Row N :=
  let u := ports w 1 (reflection w (prefixWeights e p N))
  signal dt w φ (traceRow w e p (realPair u)) (traceRow w e p (imagPair u))

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d b : Fin 3}

/-- Wyjście stosu, prawo Gaussa na całym torusie i rzeczywista odpowiedź
kroku w jego wnętrzu dla obu składowych stanu. Fazę wyjścia różniczkujemy
w `stack_delay_derivative`. Warunki na `x` ograniczają tylko odczyt lokalny. -/
theorem scattering_yee {e p : Row (n d)} {ne : LinkArray n} {np : PlaqWeight n}
    (h : d ≠ b) (hs : Stratified d b e p ne np) (he : ∀ i, e i ≠ 0) (hp : ∀ i, p i ≠ 0)
    {dt w : ℝ} (hw : OpenBand w) (ht : |dt * w / 2| < 1) (φ : ℝ) (j : ℕ) :
    let L := prefixWeights e p (n d)
    let u := ports w 1 (reflection w L)
    let r := (opticalYeeStep dt ne np)^[j] (liftState d b (launched dt w φ e p))
    let ψ := φ + j * angle dt w
    run w L u = ports w (transmission w L) 0 ∧
    opticalGauss ne r.1 = 0 ∧ opticalGauss ne r.2 = 0 ∧
    ∀ x : Sites n, j ≤ (x d).val → (x d).val + j < n d →
      let z := (run w (prefixWeights e p (x d).val) u).1
      (r.1 b x, r.2 b x) =
        (cos ψ * z.re + sin ψ * z.im, w / clockCos dt w * (sin ψ * z.re - cos ψ * z.im)) := by
  intro L u r ψ
  have hg := layer_iter_gauss h hs dt (launched dt w φ e p) j
  refine ⟨(scattering_iff hw L _ _).mpr ⟨rfl, rfl⟩, hg.1, hg.2, ?_⟩
  intro x hl hr z
  have hk := yee_trace_interior h hs he hp ht φ (realPair u) (imagPair u) j x hl hr
  have hre : traceRow w e p (realPair u) (x d) = z.re :=
    (congrArg Prod.fst (run_real w (prefixWeights e p (x d).val) u)).symm
  have him : traceRow w e p (imagPair u) (x d) = z.im :=
    (congrArg Prod.fst (run_imag w (prefixWeights e p (x d).val) u)).symm
  refine hk.trans ?_
  simp only [sample, signal, hre, him, ψ]

end SeedCore.V5.B5Shapiro
