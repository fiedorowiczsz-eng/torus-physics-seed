import SeedCore.V5.EYMH.B4EYBase
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! # Odwracalność równania strumieniowego w punkcie regularnym -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Filter
open scoped Topology

/-- Dla strumienia `k y`, `k(r) = A B`, `k'(r) = A D`.
Istnienie pochodnej `y` wynika z istnienia pochodnej strumienia. -/
theorem flux_derivative_iff {k : ℝ → ℝ} (y : ℝ → ℝ) {r A B D : ℝ} (s : ℝ)
    (hk : k r = A * B) (hd : HasDerivAt k (A * D) r) (ha : A ≠ 0) (hb : B ≠ 0) :
    HasDerivAt (fun x => k x * y x) (A * s) r ↔
      HasDerivAt y ((s - D * y r) / B) r := by
  have hn : k r ≠ 0 := hk.symm ▸ mul_ne_zero ha hb
  constructor
  · intro h
    have he : y =ᶠ[𝓝 r] (fun x => k x * y x / k x) := by
      filter_upwards [hd.continuousAt.eventually_ne hn] with x hx
      exact (mul_div_cancel_left₀ (y x) hx).symm
    refine ((h.fun_div hd hn).congr_of_eventuallyEq he).congr_deriv ?_
    rw [hk]
    field_simp [ha, hb]
  · intro h
    refine (hd.mul h).congr_deriv ?_
    rw [hk]
    field_simp [hb]
    ring

/-- Przy zerowaniu wagi równanie strumieniowe określa warunek zgodności
wartości i pierwszych pochodnych. Nie wolno wtedy wyznaczać `y'` przez iloraz. -/
theorem flux_at_zero_iff {k y : ℝ → ℝ} {r A D dy : ℝ} (s : ℝ)
    (hk : k r = 0) (hd : HasDerivAt k (A * D) r) (ha : A ≠ 0) (hy : HasDerivAt y dy r) :
    HasDerivAt (fun x => k x * y x) (A * s) r ↔ D * y r = s := by
  have h := hd.mul hy
  rw [hk, zero_mul, add_zero, mul_assoc] at h
  exact ⟨fun hs => mul_left_cancel₀ ha (h.unique hs),
    fun he => h.congr_deriv (congrArg (A * ·) he)⟩

theorem metric_derivative {μ : ℝ → ℝ} {r u : ℝ} (hr : r ≠ 0) (hμ : HasDerivAt μ u r) :
    HasDerivAt (fun x => metricN x (μ x)) ((1 - metricN r (μ r) - 2 * u) / r) r := by
  refine (((hμ.const_mul 2).fun_div (hasDerivAt_id' r) hr).const_sub 1).congr_deriv ?_
  unfold metricN
  field_simp [hr]
  ring

end SeedCore.V5.B4EY
