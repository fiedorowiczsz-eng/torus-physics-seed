import SeedCore.V5.Sector.JetFiniteSpan
import SeedCore.V5.Sector.JetFiniteODE
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Skończony test zaniku obserwabli z danych jednej chwili

Noetherowskość dostarcza skończonego układu generatorów ideału pochodnych.
Ich wartości na dowolnej danej trajektorii tworzą jednorodny układ liniowy
z ciągłymi współczynnikami. Jednoznaczność dotyczy tego układu pomocniczego.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.JetFinite

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Wariant z podaną macierzą domknięcia. Nie potrzeba hipotezy o algebrze. -/
theorem invariant_of_linear {ι : Type} [Fintype ι] {F : X → X}
    {g : ι → X → ℝ} (hg : ∀ i, ContDiff ℝ 1 (g i))
    {c : ι → ι → X → ℝ} (hc : ∀ i j, Continuous (c i j))
    (hlin : ∀ i x, along F (g i) x = ∑ j, c i j x * g j x)
    {z : ℝ → X} (hz : ∀ t, HasDerivAt z (F (z t)) t) {u : ℝ}
    (hu : ∀ i, g i (z u) = 0) : ∀ t i, g i (z t) = 0 := by
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  refine system_zero (y := fun t i => g i (z t)) (c := fun i j t => c i j (z t))
    (fun i j => (hc i j).comp hzc) ?_ hu
  intro t i
  rw [← hlin]
  exact hasDerivAt_along (hg i) (hz t)

/-- Nawet dla nieskończonej rodziny wystarcza jedna skończona lista
par (obserwabla, rząd), wybrana niezależnie od trajektorii. -/
theorem finite_subtest {ι : Type} (F : X → X) (A : Subalgebra ℝ (X → ℝ))
    [IsNoetherianRing A] (hd : Differential F A) (f : ι → X → ℝ) (hf : ∀ i, f i ∈ A) :
    ∃ (m : ℕ) (p : Fin m → ι × ℕ), ∀ (z : ℝ → X),
      (∀ t, HasDerivAt z (F (z t)) t) → ∀ u : ℝ,
      (∀ t i, f i (z t) = 0) ↔ ∀ j, jet F f (p j) (z u) = 0 := by
  obtain ⟨m, p, c, hc, hspan⟩ := hd.finite_jet_span hf
  refine ⟨m, p, ?_⟩
  intro z hz u
  constructor
  · intro h j
    exact hd.iterate_zero (hf (p j).1) hz (fun t => h t (p j).1) (p j).2 u
  · intro hu
    let succIdx (j : Fin m) := ((p j).1, (p j).2 + 1)
    have hzero : ∀ t j, jet F f (p j) (z t) = 0 := by
      refine invariant_of_linear (g := fun j => jet F f (p j))
        (c := fun i => c (succIdx i))
        (fun j => (hd _ (hd.iterate_mem (hf (p j).1) (p j).2)).1)
        (fun i j => (hd _ (hc (succIdx i) j)).1.continuous) ?_ hz hu
      intro i x
      rw [along_jet]
      exact hspan (succIdx i) x
    intro t i
    change jet F f (i, 0) (z t) = 0
    rw [hspan]
    exact Finset.sum_eq_zero fun j _ => by rw [hzero t j, mul_zero]

/-- Jeden rząd zależny od pola, algebry i rodziny obserwabli wystarcza dla
wszystkich globalnych rozwiązań i dla każdej chwili pomiaru. -/
theorem finite_test {ι : Type} [Fintype ι] (F : X → X) (A : Subalgebra ℝ (X → ℝ))
    (hA : A.FG) (hd : Differential F A) (f : ι → X → ℝ) (hf : ∀ i, f i ∈ A) :
    ∃ N : ℕ, ∀ (z : ℝ → X), (∀ t, HasDerivAt z (F (z t)) t) → ∀ u : ℝ,
      (∀ t i, f i (z t) = 0) ↔ ∀ i, ∀ k ≤ N, ((along F)^[k] (f i)) (z u) = 0 := by
  let _ : IsNoetherianRing A := isNoetherianRing_of_fg hA
  obtain ⟨m, p, hp⟩ := finite_subtest F A hd f hf
  refine ⟨Finset.univ.sup (fun j => (p j).2), ?_⟩
  intro z hz u
  constructor
  · intro h i k _
    exact hd.iterate_zero (hf i) hz (fun t => h t i) k u
  · intro h
    exact (hp z hz u).mpr fun j =>
      h (p j).1 (p j).2 (Finset.le_sup (f := fun l => (p l).2) (Finset.mem_univ j))

end SeedCore.V5.JetFinite
