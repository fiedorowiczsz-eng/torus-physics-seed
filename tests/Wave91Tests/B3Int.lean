import SeedCore.V5.Monopole.B3IntManifold
import SeedCore.V5.Monopole.B3IntRadius
import SeedCore.V5.Monopole.B3IntWinding

/-!
# Testy całkowitości i konwencji znaków

Wartości w przykładach wyznaczamy z definicji całki. Porównujemy je
z wersją ogólną dla rozmaitości oraz z kryterium szwu na prostokącie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int.Tests

open Real
open scoped Manifold ContDiff

theorem constant_degree (x : Sphere) : degreeOnSphere (fun _ => x) = 0 := by
  simp [degreeOnSphere, angularDegree, area, density, angularMap, det3]

/-- Globalnie regularny potencjał wymusza dokładnie zerowy stopień.
Warunek wyklucza z obrazu jeden z dwóch biegunów. -/
theorem single_chart_zero (f : Sphere → Sphere) (h : ContMDiff (𝓡 2) (𝓡 2) 2 f)
    (s : ℝ) (hs : s ^ 2 = 1) (hav : ∀ x : Sphere, (f x : Space) 2 + s ≠ 0) :
    degreeOnSphere f = 0 := by
  have hc := area_eq_lines (a := 0) (b := π) (c := 0) (d := 2 * π)
    (angularMap_smooth h) (angularMap_norm f) hs (fun p _ => hav (sphericalPoint p))
  have hseam (θ : ℝ) : angularMap f (θ, 0) = angularMap f (θ, 2 * π) :=
    angularMap_congr f (spherical_seam θ)
  have hn (φ : ℝ) : angularMap f (0, φ) = angularMap f (0, 0) :=
    angularMap_congr f (spherical_north φ)
  have hp (φ : ℝ) : angularMap f (π, φ) = angularMap f (π, 0) :=
    angularMap_congr f (spherical_south φ)
  rw [degreeOnSphere, angularDegree, hc, funext hseam, funext hn, funext hp, sub_self]
  simp [line, potential, minorXY]

def mirror (x : Space) : Space := !₂[x 0, -x 1, x 2]

theorem mirror_norm (x : Space) : ‖mirror x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [space_norm_sq, space_norm_sq]
  change x 0 ^ 2 + (-x 1) ^ 2 + x 2 ^ 2 = _
  rw [neg_sq]

theorem mirror_smooth : ContDiff ℝ ∞ mirror := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

theorem mirror_mem (x : Sphere) : mirror x ∈ Metric.sphere (0 : Space) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, mirror_norm]
  exact norm_eq_of_mem_sphere x

def mirrorSphere (x : Sphere) : Sphere := ⟨mirror x, mirror_mem x⟩

theorem mirrorSphere_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ mirrorSphere := by
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Space) ∞ ((↑) : Sphere → Space) :=
    contMDiff_coe_sphere (n := 2)
  exact (mirror_smooth.contMDiff.comp hc).codRestrict_sphere (n := 2) mirror_mem

/-- Odbicie w płaszczyźnie xz daje ujemny stopień. -/
theorem mirror_degree : degreeOnSphere mirrorSphere = -1 := by
  have he : angularMap mirrorSphere = windingMap (-1) := by
    funext p
    change mirror (spherical p.1 p.2) = spherical p.1 (-1 * p.2)
    ext i
    fin_cases i <;> simp [mirror, spherical]
  rw [degreeOnSphere, he, windingMap_integral]

theorem mirror_witness : ∃ z : ℤ, degreeOnSphere mirrorSphere = z ∧ z = -1 := by
  obtain ⟨z, hz⟩ := smooth_degreeOnSphere_integer mirrorSphere mirrorSphere_smooth
  refine ⟨z, hz, ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_neg, Int.cast_one, ← hz, mirror_degree]

theorem mirror_smul (r : ℝ) (x : Space) : mirror (r • x) = r • mirror x := by
  ext i
  fin_cases i <;> simp [mirror]

/-- Sprawdzenie czynnika normy w nieznormalizowanym polu na sferze
dowolnego promienia. W początku pole ma zero. -/
theorem weighted_mirror {R : ℝ} (hR : 0 < R) : weightedDegree (onRadius R mirror) = -1 := by
  have hne (x : Space) (hx : ‖x‖ = R) : mirror x ≠ 0 := by
    rw [← norm_ne_zero_iff, mirror_norm, hx]
    exact hR.ne'
  have hc : ContDiffOn ℝ 2 mirror (Metric.sphere (0 : Space) R) :=
    (mirror_smooth.of_le (by simp)).contDiffOn
  obtain ⟨z, hz, hw⟩ := degreeAt_direction_integer mirror hR hc hne
  have he : onRadius R (fun x => direction (mirror x)) = angularMap mirrorSphere := by
    funext p
    change direction (mirror (R • spherical p.1 p.2)) = mirror (spherical p.1 p.2)
    rw [direction, mirror_norm, radius_norm hR p, mirror_smul, smul_smul,
      inv_mul_cancel₀ hR.ne', one_smul]
  rw [hw, ← hz, degreeAt, he]
  exact mirror_degree

/-- Pole 2π nadal ma niezerową fazę, ponieważ okresem jest 4π. -/
theorem phase_two_pi_ne : phase (2 * π) ≠ 0 := by
  change (((2 * π) / 2 : ℝ) : Real.Angle) ≠ 0
  rw [show 2 * π / 2 = π by ring]
  exact Real.Angle.pi_ne_zero

/-- Warunek szwu jest dokładny w rodzinie kontrolnej. -/
theorem seam_iff_integer (k : ℝ) :
    (∀ θ, windingMap k (θ, 0) = windingMap k (θ, 2 * π)) ↔ ∃ z : ℤ, k = z := by
  constructor
  · intro hs
    simpa only [windingMap_integral] using
      angularDegree_integer _ (windingMap_smooth k) (windingMap_unit k) hs
        (windingMap_north k) (windingMap_south k)
  · rintro ⟨z, rfl⟩
    exact windingMap_seam z

/-- Gładka parametryzacja jednostkowa o stałych biegunach, której szew
się nie domyka. Nie daje mapy całej sfery. -/
theorem half_turn :
    ContDiff ℝ 2 (windingMap (1 / 2)) ∧ (∀ p, ‖windingMap (1 / 2) p‖ = 1) ∧
    (∀ φ, windingMap (1 / 2) (0, φ) = windingMap (1 / 2) (0, 0)) ∧
    (∀ φ, windingMap (1 / 2) (π, φ) = windingMap (1 / 2) (π, 0)) ∧
    (¬ ∀ θ, windingMap (1 / 2) (θ, 0) = windingMap (1 / 2) (θ, 2 * π)) ∧
    angularDegree (windingMap (1 / 2)) = 1 / 2 ∧
    ¬ ∃ z : ℤ, angularDegree (windingMap (1 / 2)) = z := by
  have hn : ¬ ∃ z : ℤ, (1 / 2 : ℝ) = z := by
    rintro ⟨z, hz⟩
    apply phase_two_pi_ne
    exact (phase_eq_zero_iff _).mpr ⟨z, by rw [← hz]; ring⟩
  refine ⟨windingMap_smooth _, windingMap_unit _, windingMap_north _, windingMap_south _,
    (fun hs => hn ((seam_iff_integer _).mp hs)), windingMap_integral _, ?_⟩
  rwa [windingMap_integral]

end SeedCore.V5.B3Int.Tests
