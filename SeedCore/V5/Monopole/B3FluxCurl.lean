import SeedCore.V5.Monopole.B3FluxCurrent
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Całka z rotacji potencjału klasy C¹

Stosujemy twierdzenie Gaussa do pola A × x. Jego składowa normalna jest zerowa,
a dywergencja to x · rot A. Różniczkowanie całki po kuli względem promienia
wymaga już tylko ciągłości rotacji.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Rotacja w orientacji SEED. -/
def curl (A : Current) (i : Fin 3) (x : Space) : ℝ :=
  axisDeriv (cyclicNext i) (A (cyclicPrev i)) x -
    axisDeriv (cyclicPrev i) (A (cyclicNext i)) x

private def tangent (A : Current) (i : Fin 3) (x : Space) : ℝ :=
  A (cyclicNext i) x * x (cyclicPrev i) - A (cyclicPrev i) x * x (cyclicNext i)

variable {A : Current}

theorem curl_continuous (hA : ∀ i, ContDiff ℝ 1 (A i)) (i : Fin 3) :
    Continuous (curl A i) :=
  (((hA _).continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
    (((hA _).continuous_fderiv one_ne_zero).clm_apply continuous_const)

private theorem tangent_smooth (hA : ∀ i, ContDiff ℝ 1 (A i)) (i : Fin 3) :
    ContDiff ℝ 1 (tangent A i) := by
  have hc (j : Fin 3) : ContDiff ℝ 1 (fun x : Space => x j) :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) j (𝕜 := ℝ)).contDiff
  exact ((hA _).mul (hc _)).sub ((hA _).mul (hc _))

private theorem tangent_deriv_aux {f g : Space → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (x : Space) :
    axisDeriv i (fun y => f y * y k - g y * y j) x =
      axisDeriv i f x * x k - axisDeriv i g x * x j := by
  have hd := ((hf.differentiable one_ne_zero x).hasFDerivAt.fun_mul
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x k)).fun_sub
      ((hg.differentiable one_ne_zero x).hasFDerivAt.fun_mul
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j))
  unfold axisDeriv
  rw [hd.fderiv]
  have he (l : Fin 3) (h : i ≠ l) : axis i l = 0 := by
    change (PiLp.single 2 i (1 : ℝ) : Space) l = 0
    rw [PiLp.single_apply, ite_eq_right h.symm]
  change f x * axis i k + x k * fderiv ℝ f x (axis i) -
    (g x * axis i j + x j * fderiv ℝ g x (axis i)) = _
  rw [he k hik, he j hij]
  ring

private theorem tangent_div (hA : ∀ i, ContDiff ℝ 1 (A i)) (x : Space) :
    cartesianDiv (tangent A) x = ∑ i : Fin 3, x i * curl A i x := by
  have hd (i : Fin 3) :
      axisDeriv i (tangent A i) x =
        axisDeriv i (A (cyclicNext i)) x * x (cyclicPrev i) -
          axisDeriv i (A (cyclicPrev i)) x * x (cyclicNext i) :=
    tangent_deriv_aux (hA _) (hA _)
      (show i ≠ cyclicNext i by fin_cases i <;> decide)
      (show i ≠ cyclicPrev i by fin_cases i <;> decide) x
  simp only [cartesianDiv, hd, curl, Fin.sum_univ_three]
  simp [cyclicNext, cyclicPrev]
  ring

private theorem tangent_flux (A : Current) (R : ℝ) : sphereCurrent (tangent A) R = 0 := by
  have he (n : UnitSphere) :
      (∑ i : Fin 3, (n : Space) i * tangent A i (R • (n : Space))) = 0 := by
    simp [Fin.sum_univ_three, tangent, cyclicNext, cyclicPrev]
    ring
  simp only [sphereCurrent, he, integral_zero, mul_zero]

private theorem layer_div_tangent (hA : ∀ i, ContDiff ℝ 1 (A i)) (R : ℝ) :
    sphericalLayer (cartesianDiv (tangent A)) R = R * sphereCurrent (curl A) R := by
  have he (n : UnitSphere) : cartesianDiv (tangent A) (R • (n : Space)) =
      R * ∑ i : Fin 3, (n : Space) i * curl A i (R • (n : Space)) := by
    rw [tangent_div hA, Finset.mul_sum]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  simp only [sphericalLayer, he, integral_const_mul, sphereCurrent]
  ring

/-- Znikanie całki z rotacji na każdej sferze. Potencjał może być dowolny,
bez warunków w nieskończoności. -/
theorem sphereCurrent_curl_zero (hA : ∀ i, ContDiff ℝ 1 (A i)) {R : ℝ} (hR : 0 < R) :
    sphereCurrent (curl A) R = 0 := by
  have hc := cartesianDiv_continuous (tangent_smooth hA)
  have hs := sphericalLayer_continuous hc
  have hzero : (fun r : ℝ => ∫ t in (0 : ℝ)..r, sphericalLayer (cartesianDiv (tangent A)) t)
      =ᶠ[𝓝 R] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hR] with r hr
    rw [← polar_ball hr.le (continuous_ball_integrable hc r),
      gauss_ball (tangent_smooth hA) hr.le, tangent_flux]
  have hd := intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 R)
    hs.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt
  have he := hd.unique ((hasDerivAt_const R (0 : ℝ)).congr_of_eventuallyEq hzero)
  rw [layer_div_tangent hA] at he
  exact (mul_eq_zero.mp he).resolve_left hR.ne'

end SeedCore.V5.B3Flux
