import SeedCore.V5.Monopole.B3FluxBase
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Parametryzacja sferyczna i znak orientacji -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Wektor styczny dla kąta biegunowego. -/
def thetaVec (θ φ : ℝ) : Space :=
  !₂[cos θ * cos φ, cos θ * sin φ, -sin θ]

/-- Wektor styczny dla azymutu, zerowy na biegunach. -/
def phiVec (θ φ : ℝ) : Space :=
  !₂[sin θ * -sin φ, sin θ * cos φ, 0]

theorem norm_sphere (θ φ : ℝ) : ‖sphere θ φ‖ = 1 := by
  have he : ‖sphere θ φ‖ ^ 2 = 1 := by
    rw [space_norm_sq]
    simp [sphere]
    linear_combination sin θ ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (sphere θ φ)]

theorem norm_radial_sphere {R : ℝ} (hR : 0 ≤ R) (θ φ : ℝ) :
    ‖R • sphere θ φ‖ = R := by
  rw [norm_smul, norm_sphere, mul_one, Real.norm_eq_abs, abs_of_nonneg hR]

theorem continuous_sphere : Continuous (Function.uncurry sphere) := by
  let f : ℝ × ℝ → Fin 3 → ℝ := fun t i => sphere t.1 t.2 i
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f, sphere] <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hf

private theorem hasDerivAt_space {f : ℝ → Space} {v : Space} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt f v t := by
  have hp := hasDerivAt_pi (φ := fun s i => f s i) (φ' := fun i => v i) |>.mpr h
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (fun i => f t i)).comp_hasDerivAt t hp

theorem sphere_hasDerivAt_theta (θ φ : ℝ) :
    HasDerivAt (fun t => sphere t φ) (thetaVec θ φ) θ := by
  apply hasDerivAt_space
  intro i
  fin_cases i
  · exact (hasDerivAt_sin θ).mul_const (cos φ)
  · exact (hasDerivAt_sin θ).mul_const (sin φ)
  · exact hasDerivAt_cos θ

theorem sphere_hasDerivAt_phi (θ φ : ℝ) :
    HasDerivAt (fun t => sphere θ t) (phiVec θ φ) φ := by
  apply hasDerivAt_space
  intro i
  fin_cases i
  · exact (hasDerivAt_cos φ).const_mul (sin θ)
  · exact (hasDerivAt_sin φ).const_mul (sin θ)
  · exact hasDerivAt_const _ _

theorem sphere_cross (θ φ : ℝ) :
    adjCross (thetaVec θ φ) (phiVec θ φ) = sin θ • sphere θ φ := by
  ext i
  fin_cases i <;> simp [adjCross, thetaVec, phiVec, sphere]
  linear_combination (sin θ * cos θ) * sin_sq_add_cos_sq φ

theorem det3_sphere (θ φ : ℝ) :
    det3 (sphere θ φ) (thetaVec θ φ) (phiVec θ φ) = sin θ := by
  rw [det3, sphere_cross, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_sphere, one_pow, mul_one]

theorem integral_sin_area :
    (∫ θ in (0 : ℝ)..π, ∫ _φ in (0 : ℝ)..(2 * π), sin θ) = 4 * π := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
  ring

/-- Kontrola konwencji i orientacji niezależna od danych o monopolu. -/
theorem degree_sphere : degree sphere = 1 := by
  simp only [degree, (sphere_hasDerivAt_theta _ _).deriv,
    (sphere_hasDerivAt_phi _ _).deriv, det3_sphere, integral_sin_area]
  exact one_div_mul_cancel (by positivity)

end SeedCore.V5.B3Flux
