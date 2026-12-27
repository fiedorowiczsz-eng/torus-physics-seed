import SeedCore.V5.Monopole.B3IntDifferential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rodzina kontrolna z dowolnym obrotem długości geograficznej

Obliczenie niezależne od kwantowania. Parametr k jest rzeczywisty.
Dla k niecałkowitego szew nie domyka się, więc całka na prostokącie
nie jest stopniem mapy sfery.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Real

def windingMap (k : ℝ) (p : Plane) : Space := spherical p.1 (k * p.2)

theorem windingMap_smooth (k : ℝ) : ContDiff ℝ 2 (windingMap k) := by
  have hk : ContDiff ℝ 2 (fun p : Plane => k * p.2) :=
    (contDiff_const (c := k)).mul contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_fst.sin.mul hk.cos
  · exact contDiff_fst.sin.mul hk.sin
  · exact contDiff_fst.cos

theorem windingMap_unit (k : ℝ) (p : Plane) : ‖windingMap k p‖ = 1 :=
  spherical_norm _ _

theorem windingMap_north (k φ : ℝ) : windingMap k (0, φ) = windingMap k (0, 0) := by
  simp [windingMap, spherical]

theorem windingMap_south (k φ : ℝ) : windingMap k (π, φ) = windingMap k (π, 0) := by
  simp [windingMap, spherical]

theorem windingMap_seam (k : ℤ) (θ : ℝ) :
    windingMap k (θ, 0) = windingMap k (θ, 2 * π) := by
  have hs : sin ((k : ℝ) * (2 * π)) = 0 := by
    simpa only [zero_add, sin_zero] using sin_add_int_mul_two_pi 0 k
  simp [windingMap, spherical, hs]

set_option maxHeartbeats 500000 in
theorem windingMap_density (k θ φ : ℝ) :
    density (windingMap k) (θ, φ) = k * sin θ := by
  let u := fderiv ℝ (windingMap k) (θ, φ) (1, 0)
  let v := fderiv ℝ (windingMap k) (θ, φ) (0, 1)
  have ht := theta_deriv (windingMap_smooth k) θ φ
  have hp := phi_deriv (windingMap_smooth k) θ φ
  have hk : HasDerivAt (fun t => k * t) k φ := by
    simpa using (hasDerivAt_id' φ).const_mul k
  have hu0 : u 0 = cos θ * cos (k * φ) := by
    have hu := coord_deriv ht 0
    change HasDerivAt (fun r => sin r * cos (k * φ)) (u 0) θ at hu
    exact hu.unique ((hasDerivAt_sin θ).mul_const (cos (k * φ)))
  have hu1 : u 1 = cos θ * sin (k * φ) := by
    have hu := coord_deriv ht 1
    change HasDerivAt (fun r => sin r * sin (k * φ)) (u 1) θ at hu
    exact hu.unique ((hasDerivAt_sin θ).mul_const (sin (k * φ)))
  have hu2 : u 2 = -sin θ := by
    have hu := coord_deriv ht 2
    change HasDerivAt cos (u 2) θ at hu
    exact hu.unique (hasDerivAt_cos θ)
  have hv0 : v 0 = sin θ * (-sin (k * φ) * k) := by
    have hv := coord_deriv hp 0
    change HasDerivAt (fun r => sin θ * cos (k * r)) (v 0) φ at hv
    exact hv.unique (((hasDerivAt_cos (k * φ)).comp φ hk).const_mul (sin θ))
  have hv1 : v 1 = sin θ * (cos (k * φ) * k) := by
    have hv := coord_deriv hp 1
    change HasDerivAt (fun r => sin θ * sin (k * r)) (v 1) φ at hv
    exact hv.unique (((hasDerivAt_sin (k * φ)).comp φ hk).const_mul (sin θ))
  have hv2 : v 2 = 0 := by
    have hv := coord_deriv hp 2
    change HasDerivAt (fun _ => cos θ) (v 2) φ at hv
    exact hv.unique (hasDerivAt_const φ (cos θ))
  have hx : windingMap k (θ, φ) 0 = sin θ * cos (k * φ) := rfl
  have hy : windingMap k (θ, φ) 1 = sin θ * sin (k * φ) := rfl
  have hz : windingMap k (θ, φ) 2 = cos θ := rfl
  rw [density_fderiv (windingMap_smooth k)]
  change det3 (windingMap k (θ, φ)) u v = _
  rw [det3, hx, hy, hz, hu0, hu1, hu2, hv0, hv1, hv2]
  linear_combination k * sin θ * (sin θ ^ 2 + cos θ ^ 2) * sin_sq_add_cos_sq (k * φ) +
    k * sin θ * sin_sq_add_cos_sq θ

/-- Zmienna k może mieć dowolny znak. -/
theorem windingMap_integral (k : ℝ) : angularDegree (windingMap k) = k := by
  have hp : 4 * π ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 4) pi_pos).ne'
  unfold angularDegree area
  simp_rw [windingMap_density, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin, cos_zero, cos_pi, div_mul_eq_mul_div, one_mul, div_eq_iff hp]
  ring

end SeedCore.V5.B3Int
