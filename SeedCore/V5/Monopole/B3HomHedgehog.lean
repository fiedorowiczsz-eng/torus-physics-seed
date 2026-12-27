import SeedCore.V5.Monopole.B3HomBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# B3.1. Jawny rachunek dla pola jeża

W obu zmiennych różniczkujemy mapę na całej prostej. Wzory obowiązują
także na biegunach i na obu brzegach przedziału azymutu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Hom

open SeedCore.L5_BPSHedgehog Real
open scoped Matrix.Norms.L2Operator

/-- Kryterium współrzędnościowe dla pochodnej krzywej w przestrzeni SEED. -/
theorem hasDerivAt_space {f : ℝ → Space} {v : Space} {x : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun t => f t i) (v i) x) :
    HasDerivAt f v x := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hc : HasDerivAt (fun t => L (f t)) (L v) x := hasDerivAt_pi.mpr h
  exact L.symm.hasFDerivAt.comp_hasDerivAt x hc

/-- Wektor styczny w kierunku rosnącej kolatytudy. -/
def thetaVec (θ φ : ℝ) : Space :=
  !₂[cos θ * cos φ, cos θ * sin φ, -sin θ]

/-- Wektor styczny w kierunku rosnącego azymutu. -/
def phiVec (θ φ : ℝ) : Space :=
  !₂[sin θ * (-sin φ), sin θ * cos φ, 0]

theorem spherePoint_hasDerivAt_theta (θ φ : ℝ) :
    HasDerivAt (fun t => spherePoint t φ) (thetaVec θ φ) θ := by
  apply hasDerivAt_space
  intro i
  fin_cases i
  · exact (hasDerivAt_sin θ).mul_const (cos φ)
  · exact (hasDerivAt_sin θ).mul_const (sin φ)
  · exact hasDerivAt_cos θ

theorem spherePoint_hasDerivAt_phi (θ φ : ℝ) :
    HasDerivAt (fun p => spherePoint θ p) (phiVec θ φ) φ := by
  apply hasDerivAt_space
  intro i
  fin_cases i
  · exact (hasDerivAt_cos φ).const_mul (sin θ)
  · exact (hasDerivAt_sin φ).const_mul (sin θ)
  · exact hasDerivAt_const _ _

/-- Regularność parametryzacji jako mapy z płaszczyzny. -/
theorem spherePoint_contDiff {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun x : ℝ × ℝ => spherePoint x.1 x.2) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [spherePoint] <;> fun_prop

theorem spherePoint_zero (φ : ℝ) : spherePoint 0 φ = !₂[0, 0, 1] := by
  simp [spherePoint]

theorem spherePoint_pi (φ : ℝ) : spherePoint π φ = !₂[0, 0, -1] := by
  simp [spherePoint]

theorem spherePoint_seam (θ : ℝ) : spherePoint θ (2 * π) = spherePoint θ 0 := by
  simp [spherePoint]

/-- Znak i jakobian orientacji zewnętrznej wynikają z wyznacznika. -/
theorem det3_spherePoint (θ φ : ℝ) :
    det3 (spherePoint θ φ) (thetaVec θ φ) (phiVec θ φ) = sin θ := by
  simp [det3, spherePoint, thetaVec, phiVec]
  calc
    _ = sin θ * (sin θ ^ 2 + cos θ ^ 2) * (sin φ ^ 2 + cos φ ^ 2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq, sin_sq_add_cos_sq, mul_one, mul_one]

theorem density_spherePoint (θ φ : ℝ) : density spherePoint θ φ = sin θ := by
  rw [density, (spherePoint_hasDerivAt_theta θ φ).deriv,
    (spherePoint_hasDerivAt_phi θ φ).deriv, det3_spherePoint]

/-- Współczynnik `1/(4π)` można wstawić pod obie całki. -/
theorem degree_eq_integral_kronecker (n : ℝ → ℝ → Space) :
    degree n = ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π, kronecker n θ φ := by
  simp only [degree, kronecker, intervalIntegral.integral_const_mul]

theorem degree_spherePoint : degree spherePoint = 1 := by
  simp only [degree, density_spherePoint, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  field_simp [Real.pi_ne_zero]
  ring

/-- Na sferze fizycznej o dodatnim promieniu wektor odzyskuje dokładnie
znormalizowane pole macierzowe bazowego jeża. -/
theorem pauli_hedgehogMap {R : ℝ} (hR : 0 < R) (θ φ : ℝ) :
    pauli (hedgehogMap R θ φ) =
      ‖hedgehog (sphereR R θ φ)‖⁻¹ • hedgehog (sphereR R θ φ) := by
  apply Eq.symm
  apply hedgehog_direction
  apply norm_ne_zero_iff.mp
  rw [sphereR_norm hR]
  exact hR.ne'

theorem hedgehogMap_eq {R : ℝ} (hR : 0 < R) : hedgehogMap R = spherePoint := by
  funext θ φ
  rw [hedgehogMap, hedgehogDir, sphereR_norm hR, sphereR, inv_smul_smul₀ hR.ne']

theorem density_hedgehog {R : ℝ} (hR : 0 < R) (θ φ : ℝ) :
    density (hedgehogMap R) θ φ = sin θ := by
  rw [hedgehogMap_eq hR, density_spherePoint]

theorem kronecker_hedgehog {R : ℝ} (hR : 0 < R) (θ φ : ℝ) :
    kronecker (hedgehogMap R) θ φ = sin θ / (4 * π) := by
  rw [kronecker, density_hedgehog hR]
  ring

/-- Stopień pola jeża na każdej sferze o dodatnim promieniu. -/
theorem degree_hedgehog {R : ℝ} (hR : 0 < R) : degree (hedgehogMap R) = 1 := by
  rw [hedgehogMap_eq hR, degree_spherePoint]

theorem degreeOn_hedgehogDir {R : ℝ} (hR : 0 < R) : degreeOn hedgehogDir R = 1 :=
  degree_hedgehog hR

theorem degreeS2_id : degreeS2 id = 1 := degree_spherePoint

end SeedCore.V5.B3Hom
end
