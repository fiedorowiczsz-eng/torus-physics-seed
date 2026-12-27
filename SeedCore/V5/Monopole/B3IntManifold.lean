import SeedCore.V5.Monopole.B3IntDegree
import SeedCore.V5.Monopole.B3IntSphere

/-!
# Twierdzenie dla dowolnej mapy S² → S² klasy C²
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Real
open scoped Manifold ContDiff

/-- Całkowitość całki dla map między sferami jako rozmaitościami Mathlib.
Wystarcza klasa C², również w punktach odpowiadających biegunom. -/
theorem degreeOnSphere_integer (f : Sphere → Sphere) (h : ContMDiff (𝓡 2) (𝓡 2) 2 f) :
    ∃ z : ℤ, degreeOnSphere f = z := by
  refine angularDegree_integer (angularMap f) (angularMap_smooth h) (angularMap_norm f) ?_ ?_ ?_
  · intro θ
    exact angularMap_congr f (spherical_seam θ)
  · intro φ
    exact angularMap_congr f (spherical_north φ)
  · intro φ
    exact angularMap_congr f (spherical_south φ)

/-- Wersja dla map gładkich. -/
theorem smooth_degreeOnSphere_integer (f : Sphere → Sphere)
    (h : ContMDiff (𝓡 2) (𝓡 2) ∞ f) : ∃ z : ℤ, degreeOnSphere f = z :=
  degreeOnSphere_integer f (h.of_le (by simp))

/-- Jedyny stopień całkowity wyznaczony przez całkę. -/
theorem degreeOnSphere_unique (f : Sphere → Sphere) (h : ContMDiff (𝓡 2) (𝓡 2) 2 f) :
    ∃! z : ℤ, degreeOnSphere f = z := by
  obtain ⟨z, hz⟩ := degreeOnSphere_integer f h
  refine ⟨z, hz, fun y hy => ?_⟩
  exact Int.cast_injective (hy.symm.trans hz)

end SeedCore.V5.B3Int
