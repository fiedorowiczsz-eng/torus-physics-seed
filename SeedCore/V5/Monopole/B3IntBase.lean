import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Stopień sferyczny w konwencji BPS

`degree` liczy całkę mapy zadanej na przestrzeni otaczającej, ograniczonej do
sfery jednostkowej. `angularDegree` stosuje tę samą normalizację bezpośrednio
do parametryzacji. Kolejność zmiennych i orientacja to (θ, φ).
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Real

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := ℝ × ℝ

/-- Sfera jednostkowa z biegunem północnym przy θ = 0. -/
def spherical (θ φ : ℝ) : Space :=
  !₂[sin θ * cos φ, sin θ * sin φ, cos θ]

/-- Iloczyn mieszany w orientacji (x, y, z). -/
def det3 (n u v : Space) : ℝ :=
  n 0 * (u 1 * v 2 - u 2 * v 1) +
  n 1 * (u 2 * v 0 - u 0 * v 2) +
  n 2 * (u 0 * v 1 - u 1 * v 0)

/-- Gęstość stopnia przed normalizacją. -/
def density (n : Plane → Space) (p : Plane) : ℝ :=
  det3 (n p) (deriv (fun θ => n (θ, p.2)) p.1) (deriv (fun φ => n (p.1, φ)) p.2)

/-- Całka na prostokącie (najpierw całkujemy po φ). -/
def area (n : Plane → Space) (a b c d : ℝ) : ℝ :=
  ∫ θ in a..b, ∫ φ in c..d, density n (θ, φ)

/-- Znormalizowana całka w zmiennych sferycznych. -/
def angularDegree (n : Plane → Space) : ℝ :=
  (1 / (4 * π)) * area n 0 π 0 (2 * π)

/-- Stopień ograniczenia do sfery jednostkowej. -/
def degree (f : Space → Space) : ℝ :=
  angularDegree (fun p => f (spherical p.1 p.2))

theorem space_norm_sq (x : Space) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem spherical_norm (θ φ : ℝ) : ‖spherical θ φ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [space_norm_sq]
  change (sin θ * cos φ) ^ 2 + (sin θ * sin φ) ^ 2 + cos θ ^ 2 = (1 : ℝ) ^ 2
  linear_combination sin θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

theorem spherical_smooth : ContDiff ℝ 2 (fun p : Plane => spherical p.1 p.2) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_fst.sin.mul contDiff_snd.cos
  · exact contDiff_fst.sin.mul contDiff_snd.sin
  · exact contDiff_fst.cos

theorem spherical_seam (θ : ℝ) : spherical θ 0 = spherical θ (2 * π) := by
  simp [spherical]

theorem spherical_north (φ : ℝ) : spherical 0 φ = spherical 0 0 := by
  simp [spherical]

theorem spherical_south (φ : ℝ) : spherical π φ = spherical π 0 := by
  simp [spherical]

end SeedCore.V5.B3Int
