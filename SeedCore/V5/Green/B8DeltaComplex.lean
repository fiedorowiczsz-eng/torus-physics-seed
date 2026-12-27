import SeedCore.V5.Green.B8DeltaTestLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Complex test functions, with the complex-linear convention for the pairing.
Both kernels are real-valued, so taking real and imaginary parts commutes
with the discrete pairing and with the absolutely convergent volume integral.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

def sampledPotentialComplex (k : ℕ) (h : ℝ) (f : R3 → ℂ) : ℂ :=
  ∑ i : Cube k, (h ^ 3 * (pointGreen k i / h)) • f (grid h i)

theorem sampledPotentialComplex_eq (k : ℕ) (h : ℝ) (f : R3 → ℂ) :
    sampledPotentialComplex k h f =
      (sampledPotential k h (fun x ↦ (f x).re) : ℂ) +
        (sampledPotential k h (fun x ↦ (f x).im) : ℂ) * Complex.I := by
  rw [← Complex.re_add_im (sampledPotentialComplex k h f)]
  simp only [sampledPotentialComplex, sampledPotential, Complex.re_sum, Complex.im_sum,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]

theorem complex_green_integral_eq {f : R3 → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ x, green x • f x) =
      ((∫ x, green x * (f x).re : ℝ) : ℂ) + ((∫ x, green x * (f x).im : ℝ) : ℂ) * Complex.I := by
  have hi := integrable_green_smul hf hc
  have hr : (∫ x, green x • f x).re = ∫ x, (green x • f x).re := (integral_re hi).symm
  have hi' : (∫ x, green x • f x).im = ∫ x, (green x • f x).im := (integral_im hi).symm
  rw [← Complex.re_add_im (∫ x, green x • f x), hr, hi']
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {f : R3 → ℂ}

theorem sampledPotentialComplex_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun j ↦ sampledPotentialComplex (k j) (h j) f) l (𝓝 (∫ x, green x • f x)) := by
  have hr := sampledPotential_limit hh hL (f := fun x ↦ (f x).re)
    (Complex.continuous_re.comp hf) (hc.comp_left (g := Complex.re) rfl)
  have hi := sampledPotential_limit hh hL (f := fun x ↦ (f x).im)
    (Complex.continuous_im.comp hf) (hc.comp_left (g := Complex.im) rfl)
  rw [complex_green_integral_eq hf hc]
  simp only [sampledPotentialComplex_eq]
  exact ((Complex.continuous_ofReal.tendsto _).comp hr).add
    (((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I)

open Laplacian in
theorem sampledPotentialComplex_poisson (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Tendsto (fun j ↦ sampledPotentialComplex (k j) (h j) (fun x ↦ -(Δ f x))) l
      (𝓝 (f 0)) := by
  have ht := sampledPotentialComplex_limit hh hL (f := fun x ↦ -(Δ f x))
    (laplacian_continuous hf).neg (laplacian_compact hc).neg
  rw [integral_green_neg_laplacian hf hc] at ht
  exact ht

end SeedCore.V5.B8Delta
