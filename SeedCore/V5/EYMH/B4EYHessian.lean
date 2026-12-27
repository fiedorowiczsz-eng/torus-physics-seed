import SeedCore.V5.EYMH.B4EYJet

/-! # Osobliwości części kinetycznej z rzeczywistych drugich pochodnych -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Coord

/-- Druga pochodna L po prędkościach radialnych. -/
def velocityHessian (αG lam r : ℝ) (z : Jet) (i j : Coord) : ℝ :=
  deriv (fun t => dSlope αG lam r (shift z ⟨0, basis j⟩ t) i) 0

def velocityCoefficient (αG r : ℝ) (z : Jet) : Four
  | mass => 0
  | logA => 0
  | yangMills => -2 * αG * Real.exp (z.q logA) * metricN r (z.q mass)
  | higgs => -αG * Real.exp (z.q logA) * metricN r (z.q mass) * r ^ 2

/-- Macierz jest diagonalna. Oba wiersze sektora grawitacyjnego są zerowe,
więc nie można oczekiwać regularnego układu czterech równań drugiego rzędu. -/
theorem hessian_diagonal (αG lam : ℝ) {r : ℝ} (hr : r ≠ 0) (z : Jet) (i j : Coord) :
    velocityHessian αG lam r z i j = velocityCoefficient αG r z i * basis j i := by
  let k := velocityCoefficient αG r z i
  have he : (fun t => dSlope αG lam r (shift z ⟨0, basis j⟩ t) i) =
      fun t => momentum αG r z i + t * (k * basis j i) := by
    funext t
    rw [dSlope_eq αG lam hr]
    unfold k
    cases i <;> simp only [shift, momentum, velocityCoefficient, Pi.zero_apply, mul_zero, add_zero]
      <;> ring
  unfold velocityHessian
  rw [he]
  exact (affine_derivative _ _ _).deriv

/-- Wyznacznik bloku drugich pochodnych po W′ i H′. -/
def matterDet (αG lam r : ℝ) (z : Jet) : ℝ :=
  velocityHessian αG lam r z yangMills yangMills * velocityHessian αG lam r z higgs higgs -
    velocityHessian αG lam r z yangMills higgs * velocityHessian αG lam r z higgs yangMills

theorem matterDet_value (αG lam : ℝ) {r : ℝ} (hr : r ≠ 0) (z : Jet) :
    matterDet αG lam r z =
      2 * αG ^ 2 * Real.exp (z.q logA) ^ 2 * metricN r (z.q mass) ^ 2 * r ^ 2 := by
  simp [matterDet, hessian_diagonal αG lam hr, velocityCoefficient, basis]
  ring

theorem matterDet_ne_iff (αG lam : ℝ) {r : ℝ} (hr : r ≠ 0) (z : Jet) :
    matterDet αG lam r z ≠ 0 ↔ αG ≠ 0 ∧ metricN r (z.q mass) ≠ 0 := by
  rw [matterDet_value αG lam hr]
  simp [hr, (Real.exp_pos (z.q logA)).ne']

end SeedCore.V5.B4EY
