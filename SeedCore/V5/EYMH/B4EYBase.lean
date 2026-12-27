import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-!
# Sferyczny funkcjonał EYMH

Współrzędna powierzchniowa `r`, `N = 1 - 2μ/r`, `δ = log A`.
Metryka statyczna ma współczynniki `-A² N` i `1/N` tam, gdzie `N > 0`.
Używamy zredukowanego działania w jednostkach BFM, po usunięciu wyrazu
brzegowego i stałego czynnika. Czynnik sprzężenia mnoży część materii.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set

/-- Cztery niezależne zmienne zredukowanego działania. -/
inductive Coord
  | mass | logA | yangMills | higgs
  deriving DecidableEq

open Coord

abbrev Four := Coord → ℝ
abbrev Fields := Coord → ℝ → ℝ

/-- Jawne wprowadzenie profili w kolejności `μ, δ, W, H`. -/
def profiles (μ δ W H : ℝ → ℝ) : Fields
  | mass => μ
  | logA => δ
  | yangMills => W
  | higgs => H

/-- Wartości pól i ich pochodne radialne. -/
structure Jet where
  q : Four
  p : Four

def jet (f : Fields) (r : ℝ) : Jet :=
  ⟨fun i => f i r, fun i => deriv (f i) r⟩

def vary (f v : Fields) (t : ℝ) : Fields := fun i r => f i r + t * v i r

def shift (z u : Jet) (t : ℝ) : Jet :=
  ⟨fun i => z.q i + t * u.q i, fun i => z.p i + t * u.p i⟩

@[simp] theorem shift_zero (z u : Jet) : shift z u 0 = z := by simp [shift]

def metricN (r μ : ℝ) : ℝ := 1 - 2 * μ / r

def kinetic (r wp hp : ℝ) : ℝ := wp ^ 2 + (1 / 2 : ℝ) * r ^ 2 * hp ^ 2

def potential (lam r w h : ℝ) : ℝ :=
  (w ^ 2 - 1) ^ 2 / (2 * r ^ 2) + w ^ 2 * h ^ 2 +
    (lam / 4) * r ^ 2 * (h ^ 2 - 1) ^ 2

def energy (lam r : ℝ) (z : Jet) : ℝ :=
  metricN r (z.q mass) * kinetic r (z.p yangMills) (z.p higgs) +
    potential lam r (z.q yangMills) (z.q higgs)

/-- Gęstość bez odwołań do równań ruchu. Składnik grawitacyjny to `A μ'`. -/
def lagrangian (αG lam r : ℝ) (z : Jet) : ℝ :=
  Real.exp (z.q logA) * (z.p mass - αG * energy lam r z)

/-- Działanie na pierścieniu. -/
def action (αG lam a b : ℝ) (f : Fields) : ℝ :=
  ∫ r in a..b, lagrangian αG lam r (jet f r)

/-- Zwykła pochodna istnieje także w punktach końcowych.
Poza przedziałem nie żądamy ciągłości ani warunków asymptotycznych. -/
structure C1 (a b : ℝ) (u : ℝ → ℝ) : Prop where
  diff : ∀ r ∈ Icc a b, DifferentiableAt ℝ u r
  contDeriv : ContinuousOn (deriv u) (Icc a b)

def Regular (a b : ℝ) (f : Fields) : Prop := ∀ i, C1 a b (f i)

/-- Do silnej postaci równań potrzeba drugich pochodnych W i H. -/
structure ClassicalData (a b : ℝ) (f : Fields) : Prop where
  reg : Regular a b f
  yangMills₂ : C1 a b (deriv (f yangMills))
  higgs₂ : C1 a b (deriv (f higgs))

def FixedEnds (a b : ℝ) (v : Fields) : Prop := ∀ i, v i a = 0 ∧ v i b = 0

/-- Stacjonarność jest własnością pochodnych rzeczywistych liczb
`S[f + t v]`. W definicji nie ma wzoru na pierwszą wariację. -/
def Stationary (αG lam a b : ℝ) (f : Fields) : Prop :=
  ∀ v, Regular a b v → FixedEnds a b v →
    HasDerivAt (fun t => action αG lam a b (vary f v t)) 0 0

variable {a b : ℝ} {u : ℝ → ℝ} {f v : Fields}

theorem C1.cont (h : C1 a b u) : ContinuousOn u (Icc a b) :=
  fun r hr => (h.diff r hr).continuousAt.continuousWithinAt

theorem C1.of_contDiff (h : ContDiff ℝ 1 u) : C1 a b u :=
  ⟨fun r _ => (contDiff_one_iff_deriv.mp h).1 r, h.continuous_deriv_one.continuousOn⟩

theorem C1.const (a b c : ℝ) : C1 a b (fun _ => c) :=
  C1.of_contDiff contDiff_const

theorem jet_vary (hf : Regular a b f) (hv : Regular a b v) (t : ℝ)
    {r : ℝ} (hr : r ∈ Icc a b) :
    jet (vary f v t) r = shift (jet f r) (jet v r) t := by
  unfold jet shift vary
  congr 1
  funext i
  exact (((hf i).diff r hr).hasDerivAt.add
    (((hv i).diff r hr).hasDerivAt.const_mul t)).deriv

end SeedCore.V5.B4EY
