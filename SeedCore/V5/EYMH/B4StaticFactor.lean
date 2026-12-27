import SeedCore.V5.EYMH.B4StaticJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Curvature

open SeedCore.V5.B4Birk SeedCore.V5.B4EY
open B4Birk.Axis Set Filter Topology

/-- The factor multiplying −dt² in the two common charts. -/
def timeFactor (A N : ℝ → ℝ) (s : ℝ) := A s ^ 2 * N s

variable {A N : ℝ → ℝ} {y : ℝ}

theorem first_factor (ha : DifferentiableAt ℝ A y) (hn : DifferentiableAt ℝ N y) :
    deriv (timeFactor A N) y =
      2*A y*deriv A y*N y + A y ^ 2 * deriv N y := by
  simpa using! ((ha.hasDerivAt.fun_pow 2).mul hn.hasDerivAt).deriv

theorem second_factor (ha : ContDiffAt ℝ 2 A y) (hn : ContDiffAt ℝ 2 N y) :
    deriv (deriv (timeFactor A N)) y =
      2 * (deriv A y ^ 2 + A y * deriv (deriv A) y) * N y +
      4 * A y * deriv A y * deriv N y + A y ^ 2 * deriv (deriv N) y := by
  have he : deriv (timeFactor A N) =ᶠ[𝓝 y] fun x =>
      2*A x*deriv A x*N x + A x^2 * deriv N x := by
    filter_upwards [ha.eventually (by simp),hn.eventually (by simp)] with x hx hy
    exact first_factor (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have da := (ha.differentiableAt (by simp)).hasDerivAt
  have dn := (hn.differentiableAt (by simp)).hasDerivAt
  have dda := ((ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have ddn := ((hn.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  rw [he.deriv_eq]
  refine (((((da.const_mul 2).mul dda).mul dn).add ((da.fun_pow 2).mul ddn)).deriv).trans ?_
  dsimp only [Pi.mul_apply]
  ring

theorem first_determinant {g x b : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g y) (hx : DifferentiableAt ℝ x y) (hb : DifferentiableAt ℝ b y)
    (ha : DifferentiableAt ℝ A y) (hh : ∀ᶠ r in 𝓝 y, g r*b r + x r^2 = A r^2) :
    deriv g y * b y + g y * deriv b y + 2*x y*deriv x y = 2*A y*deriv A y := by
  have hd := (hg.hasDerivAt.mul hb.hasDerivAt).add (hx.hasDerivAt.fun_pow 2)
  simpa using hd.unique ((ha.hasDerivAt.fun_pow 2).congr_of_eventuallyEq hh)

end SeedCore.V5.B4Curvature
