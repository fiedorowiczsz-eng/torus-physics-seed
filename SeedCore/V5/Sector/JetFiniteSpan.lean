import SeedCore.V5.Sector.JetFiniteAdjoin
import SeedCore.V5.Sector.JetFiniteIdeal

/-!
# Ideał wszystkich pochodnych

Współczynniki wybieramy w algebrze funkcji na całej przestrzeni stanów,
przed wyborem trajektorii i chwili początkowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.JetFinite

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type}

/-- Indeks zawiera numer obserwabli oraz rząd jej pochodnej. -/
def jet (F : X → X) (f : ι → X → ℝ) (p : ι × ℕ) : X → ℝ := (along F)^[p.2] (f p.1)

theorem along_jet (F : X → X) (f : ι → X → ℝ) (p : ι × ℕ) :
    along F (jet F f p) = jet F f (p.1, p.2 + 1) :=
  (Function.iterate_succ_apply' (along F) p.2 (f p.1)).symm

/-- Skończona podrodzina pochodnych generuje wszystkie pochodne nad A.
Wniosek pozostaje prawdziwy przy nieskończenie wielu obserwablach. -/
theorem Differential.finite_jet_span {F : X → X} {A : Subalgebra ℝ (X → ℝ)}
    (hd : Differential F A) [IsNoetherianRing A] {f : ι → X → ℝ} (hf : ∀ i, f i ∈ A) :
    ∃ (m : ℕ) (p : Fin m → ι × ℕ) (c : ι × ℕ → Fin m → X → ℝ),
      (∀ k j, c k j ∈ A) ∧
      ∀ k x, jet F f k x = ∑ j, c k j x * jet F f (p j) x := by
  let b : ι × ℕ → A := fun k => ⟨jet F f k, hd.iterate_mem (hf k.1) k.2⟩
  obtain ⟨m, p, c, hc⟩ := finite_coefficients b
  refine ⟨m, p, fun k j => (c k j).val, fun k j => (c k j).property, ?_⟩
  intro k x
  have H := congrArg A.val (hc k)
  rw [map_sum] at H
  have Hx := congrFun H x
  rw [Finset.sum_apply] at Hx
  exact Hx

end SeedCore.V5.JetFinite
