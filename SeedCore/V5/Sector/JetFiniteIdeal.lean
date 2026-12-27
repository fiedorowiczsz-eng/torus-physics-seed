import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.Choose

/-!
# Skończona podrodzina generująca ideał

Ważny jest wybór elementów pierwotnej rodziny. Dowolny skończony układ
generatorów ideału nie musiałby sam składać się z testowanych pochodnych.
-/

set_option autoImplicit false

namespace SeedCore.V5.JetFinite

/-- Każdy element rodziny jest kombinacją tego samego skończonego podukładu.
Dopuszczamy rodzinę pustą i nie zakładamy liniowej niezależności. -/
theorem finite_coefficients {R : Type} [CommRing R] [IsNoetherianRing R]
    {κ : Type} (b : κ → R) :
    ∃ (m : ℕ) (p : Fin m → κ) (c : κ → Fin m → R),
      ∀ k, b k = ∑ j, c k j * b (p j) := by
  obtain ⟨s, hs, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range b)).mp
      (IsNoetherian.noetherian _)
  obtain ⟨m, e, _, he⟩ := s.finite_toSet.fin_param
  have hex (j : Fin m) : ∃ k, b k = e j := hs (by rw [← he]; exact Set.mem_range_self j)
  choose p hp using hex
  have hmem (k : κ) : b k ∈ Ideal.span (Set.range fun j => b (p j)) := by
    rw [show (fun j => b (p j)) = e from funext hp, he]
    change b k ∈ Submodule.span R (s : Set R)
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self k)
  choose c hc using fun k => Ideal.mem_span_range_iff_exists_fun.mp (hmem k)
  exact ⟨m, p, c, fun k => (hc k).symm⟩

end SeedCore.V5.JetFinite
