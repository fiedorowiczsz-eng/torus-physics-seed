import SeedCore.V5.EYMH.B4EYBase
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.FieldSimp

/-! # Przeszkoda przy r = 0 mimo gładkich profili -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord MeasureTheory

def singularCore : Fields :=
  profiles (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)

theorem singularCore_classical (a b : ℝ) : ClassicalData a b singularCore := by
  constructor
  · intro i
    cases i <;> exact C1.const _ _ _
  · simp only [singularCore, profiles, deriv_const']
    exact C1.const a b 0
  · simp only [singularCore, profiles, deriv_const']
    exact C1.const a b 0

theorem singularCore_density (lam r : ℝ) :
    lagrangian 1 lam r (jet singularCore r) = -(1 / (2 * r ^ 2)) := by
  simp [lagrangian, energy, potential, kinetic, jet, singularCore, profiles]

/-- Mnożenie gęstości przez ciągłą funkcję `-2r` dałoby całkowalność 1/r. -/
theorem origin_nonintegrable (lam : ℝ) {b : ℝ} (hb : 0 < b) :
    ¬ IntervalIntegrable (fun r => lagrangian 1 lam r (jet singularCore r)) volume 0 b := by
  intro hi
  have hc : ContinuousOn (fun r : ℝ => -2 * r) (uIcc 0 b) :=
    continuousOn_const.mul continuousOn_id
  have he : (fun r => lagrangian 1 lam r (jet singularCore r) * (-2 * r)) =
      (fun r : ℝ => r⁻¹) := by
    funext r
    rw [singularCore_density]
    by_cases hr : r = 0
    · simp [hr]
    · field_simp [hr]
  have h := hi.mul_continuousOn hc
  rw [he, intervalIntegrable_inv_iff] at h
  exact h.elim hb.ne (fun hn => hn left_mem_uIcc)

/-- Wartość zastępcza całki w bibliotece nie stanowi wartości fizycznej. -/
theorem origin_totalized_value (lam : ℝ) {b : ℝ} (hb : 0 < b) :
    action 1 lam 0 b singularCore = 0 :=
  intervalIntegral.integral_undef (origin_nonintegrable lam hb)

end SeedCore.V5.B4EY
