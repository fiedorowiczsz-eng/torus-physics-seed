import SeedCore.V5.Monopole.B3IntBase
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Mapy z S² do S²

Bezpośredni interfejs do sfery Mathlib jako rozmaitości. Nie wybieramy
gładkiego przedłużenia mapy z tej sfery do otaczającej przestrzeni.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Real
open scoped Manifold ContDiff

abbrev Sphere : Type := ↥(Metric.sphere (0 : Space) 1)

theorem spherical_mem (p : Plane) :
    spherical p.1 p.2 ∈ Metric.sphere (0 : Space) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, spherical_norm]

def sphericalPoint (p : Plane) : Sphere :=
  ⟨spherical p.1 p.2, spherical_mem p⟩

theorem sphericalPoint_smooth :
    ContMDiff 𝓘(ℝ, Plane) (𝓡 2) 2 sphericalPoint := by
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact spherical_smooth.contMDiff.codRestrict_sphere (n := 2) spherical_mem

def angularMap (f : Sphere → Sphere) (p : Plane) : Space :=
  (f (sphericalPoint p) : Space)

def degreeOnSphere (f : Sphere → Sphere) : ℝ := angularDegree (angularMap f)

theorem angularMap_smooth {f : Sphere → Sphere} (h : ContMDiff (𝓡 2) (𝓡 2) 2 f) :
    ContDiff ℝ 2 (angularMap f) := by
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Space) 2 ((↑) : Sphere → Space) :=
    contMDiff_coe_sphere (n := 2)
  exact (hc.comp (h.comp sphericalPoint_smooth)).contDiff

theorem angularMap_norm (f : Sphere → Sphere) (p : Plane) :
    ‖angularMap f p‖ = 1 := by
  have hm := (f (sphericalPoint p)).property
  rw [Metric.mem_sphere, dist_zero_right] at hm
  exact hm

theorem angularMap_congr (f : Sphere → Sphere) {p q : Plane}
    (h : spherical p.1 p.2 = spherical q.1 q.2) : angularMap f p = angularMap f q := by
  have he : sphericalPoint p = sphericalPoint q := Subtype.ext h
  rw [angularMap, angularMap, he]

/-- Obie definicje dają tę samą liczbę, gdy mapy zgadzają się na sferze. -/
theorem degreeOnSphere_eq_degree {f : Sphere → Sphere} {g : Space → Space}
    (h : ∀ x : Sphere, (f x : Space) = g x) : degreeOnSphere f = degree g := by
  unfold degreeOnSphere degree
  exact congrArg angularDegree (funext fun p => h (sphericalPoint p))

end SeedCore.V5.B3Int
