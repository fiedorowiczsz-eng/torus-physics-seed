import SeedCore.V5.EYMH.B4EYSplit
import SeedCore.V5.EYMH.B4EYBFM
import SeedCore.V5.EYMH.B4EYFlux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kontrola normalizacji wyrazu grawitacyjnego

Punktem wyjścia kontroli jest jawny sferyczny wzór na skalar krzywizny
w cechowaniu powierzchniowym. Pokazujemy rachunek pochodnej całkowitej
i dokładną relację dwóch całek. Nie jest to konstrukcja tensora Ricciego
ani wyprowadzenie dynamiki Einsteina z teorii mikroskopowej.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord MeasureTheory

/-- Wyrażenie radialne dla metryki o współczynnikach `-A² N, 1/N`.
Wzór użyty po skróceniu czynników N. -/
def scalarR (r A Ap App N Np Npp : ℝ) : ℝ :=
  -Npp - 3 * Ap * Np / A - 2 * N * App / A - 4 * Np / r -
    4 * N * Ap / (A * r) + 2 * (1 - N) / r ^ 2

def radialR (f : Fields) (r : ℝ) : ℝ :=
  scalarR r (radialA f r) (deriv (radialA f) r) (deriv (deriv (radialA f)) r)
    (radialN f r) (deriv (radialN f) r) (deriv (deriv (radialN f)) r)

def metricBoundary (f : Fields) (r : ℝ) : ℝ :=
  r ^ 2 * (radialA f r * deriv (radialN f) r + 2 * radialN f r * deriv (radialA f) r)

def curvatureAction (αG lam a b : ℝ) (f : Fields) : ℝ :=
  ∫ r in a..b, radialA f r * (r ^ 2 * radialR f r / 4 - αG * energy lam r (jet f r))

/-- Rozpisana reguła iloczynu dla pochodnej wyrazu brzegowego. -/
theorem metric_boundary_algebra {r A : ℝ} (hr : r ≠ 0) (ha : A ≠ 0)
    (Ap App N Np Npp m : ℝ) (hm : 1 - N - r * Np = 2 * m) :
    2 * r * (A * Np + 2 * N * Ap) + r ^ 2 *
      (Ap * Np + A * Npp + (2 * Np * Ap + 2 * N * App)) =
      4 * A * m - A * r ^ 2 * scalarR r A Ap App N Np Npp := by
  have he : m = (1 - N - r * Np) / 2 := by rw [hm, mul_div_cancel_left₀ _ two_ne_zero]
  rw [he, scalarR]
  field_simp [hr, ha]
  ring

variable {a b : ℝ} {f : Fields}

structure MetricData (a b : ℝ) (f : Fields) : Prop where
  reg : Regular a b f
  lapse₂ : C1 a b (deriv (radialA f))
  metric₂ : C1 a b (deriv (radialN f))

theorem MetricData.boundary_c1 (h : MetricData a b f) (ha : 0 < a) :
    C1 a b (metricBoundary f) :=
  (C1.id a b).square.mul ((h.reg.lapse_c1.mul h.metric₂).add
    (((C1.const a b 2).mul (h.reg.metric_c1 ha)).mul h.lapse₂))

theorem MetricData.boundary_derivative (h : MetricData a b f) (ha : 0 < a)
    {r : ℝ} (hr : r ∈ Icc a b) :
    deriv (metricBoundary f) r =
      4 * radialA f r * deriv (f mass) r - radialA f r * r ^ 2 * radialR f r := by
  have hn := radial_ne ha hr
  have hdA : HasDerivAt (radialA f) (deriv (radialA f) r) r :=
    (h.reg.lapse_c1.diff r hr).hasDerivAt
  have hdN : HasDerivAt (radialN f) (deriv (radialN f) r) r :=
    ((h.reg.metric_c1 ha).diff r hr).hasDerivAt
  have hN := hdN.unique (metric_derivative hn ((h.reg mass).diff r hr).hasDerivAt)
  have he : 1 - radialN f r - r * deriv (radialN f) r = 2 * deriv (f mass) r := by
    rw [hN, mul_div_cancel₀ _ hn]
    unfold radialN
    ring
  have h₁ := hdA.mul (h.metric₂.diff r hr).hasDerivAt
  have h₂ := (hdN.const_mul 2).mul (h.lapse₂.diff r hr).hasDerivAt
  have hr₂ : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  exact (hr₂.mul (h₁.add h₂)).deriv.trans
    (metric_boundary_algebra hn (radialA_pos f r).ne' _ _ _ _ _ _ he)

/-- Przed całkowaniem przez części i po nim działania różnią się dokładnie
podanym wyrazem brzegowym. -/
theorem curvature_action_reduction (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (h : MetricData a b f) :
    curvatureAction αG lam a b f = action αG lam a b f -
      (metricBoundary f b - metricBoundary f a) / 4 := by
  have hc := h.boundary_c1 ha
  have hi : IntervalIntegrable (deriv (metricBoundary f)) volume a b :=
    hc.contDeriv.intervalIntegrable_of_Icc hab
  have hd : ∀ r ∈ uIcc a b, DifferentiableAt ℝ (metricBoundary f) r := by
    rw [uIcc_of_le hab]
    exact hc.diff
  unfold action curvatureAction
  rw [← intervalIntegral.integral_deriv_eq_sub hd hi, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (density_integrable αG lam ha hab h.reg) (hi.div_const 4)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro r hr
  change radialA f r * (r ^ 2 * radialR f r / 4 - αG * energy lam r (jet f r)) =
    radialA f r * (deriv (f mass) r - αG * energy lam r (jet f r)) -
      deriv (metricBoundary f) r / 4
  rw [h.boundary_derivative ha hr]
  ring

end SeedCore.V5.B4EY
