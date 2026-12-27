import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.RingTheory.Adjoin.FG

/-!
# Pochodna Liego obserwabli

Przestrzeń stanów może być nieskończenie wymiarowa. Regularność i domknięcie
dotyczą tylko wybranej algebry funkcji rzeczywistych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.JetFinite

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pochodna funkcji w kierunku pola, liczona w punkcie stanu. -/
def along (F : X → X) (f : X → ℝ) (x : X) : ℝ := fderiv ℝ f x (F x)

/-- Każda obserwabla jest klasy C¹, a jej pochodna wzdłuż pola należy do algebry. -/
def Differential (F : X → X) (A : Subalgebra ℝ (X → ℝ)) : Prop :=
  ∀ f ∈ A, ContDiff ℝ 1 f ∧ along F f ∈ A

end SeedCore.V5.JetFinite
