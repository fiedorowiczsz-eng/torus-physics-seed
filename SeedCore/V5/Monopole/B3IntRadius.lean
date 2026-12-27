import SeedCore.V5.Monopole.B3IntDegree
import SeedCore.V5.Monopole.B3IntNormalize

/-!
# Całkowitość na ustalonej sferze przestrzennej

Dla pola o niezerowej wartości w każdym punkcie tej sfery wniosek
obejmuje także formułę z dzieleniem przez trzecią potęgę normy.
Nie wymaga istnienia pola kierunków w środku kuli.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

def degreeAt (R : ℝ) (F : Space → Space) : ℝ := angularDegree (onRadius R F)

theorem degreeAt_eq_degree (R : ℝ) (F : Space → Space) :
    degreeAt R F = degree (fun x => F (R • x)) := rfl

theorem degreeAt_integer_of_angular {R : ℝ} {F : Space → Space}
    (h : ContDiff ℝ 2 (onRadius R F)) (hn : ∀ p, ‖onRadius R F p‖ = 1) :
    ∃ z : ℤ, degreeAt R F = z :=
  angularDegree_integer (onRadius R F) h hn
    (fun θ => congrArg (fun x : Space => F (R • x)) (spherical_seam θ))
    (fun φ => congrArg (fun x : Space => F (R • x)) (spherical_north φ))
    (fun φ => congrArg (fun x : Space => F (R • x)) (spherical_south φ))

/-- Jednostkowe pole kierunków na sferze o dodatnim promieniu. -/
theorem degreeAt_integer (F : Space → Space) {R : ℝ} (hR : 0 < R)
    (h : ContDiffOn ℝ 2 F (Metric.sphere (0 : Space) R))
    (hn : ∀ x, ‖x‖ = R → ‖F x‖ = 1) : ∃ z : ℤ, degreeAt R F = z :=
  degreeAt_integer_of_angular (onRadius_smooth hR h) (fun p => hn _ (radius_norm hR p))

/-- Dwie równe liczby całkowite dla pola Φ niezerowego na S²_R.
Pierwsza pochodzi z kierunku Φ/‖Φ‖, druga z gęstości
det(Φ, ∂θ Φ, ∂φ Φ)/‖Φ‖³ dla wartości pola na tej samej sferze. -/
theorem degreeAt_direction_integer (Φ : Space → Space) {R : ℝ} (hR : 0 < R)
    (h : ContDiffOn ℝ 2 Φ (Metric.sphere (0 : Space) R))
    (hne : ∀ x, ‖x‖ = R → Φ x ≠ 0) :
    ∃ z : ℤ, degreeAt R (fun x => direction (Φ x)) = z ∧
      weightedDegree (onRadius R Φ) = z := by
  have hf := onRadius_smooth hR h
  have hn (p : Plane) : onRadius R Φ p ≠ 0 := hne _ (radius_norm hR p)
  obtain ⟨z, hz⟩ := degreeAt_integer_of_angular (R := R) (F := fun x => direction (Φ x))
    (direction_smooth hf hn) (fun p => direction_unit (hn p))
  exact ⟨z, hz, (weightedDegree_eq hf hn).trans hz⟩

end SeedCore.V5.B3Int
