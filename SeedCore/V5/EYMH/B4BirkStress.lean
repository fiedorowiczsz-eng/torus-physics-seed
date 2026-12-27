import SeedCore.V5.EYMH.B4BirkEinstein
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Electromagnetic stress in the general spherical areal chart, computed by
raising indices of a two-form. The mixed time-radius component is retained.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Axis

/-- Spherically invariant two-form entries in the orbit and sphere blocks. -/
def skew (e b : ℝ) : Axis → Axis → ℝ
  | t, r => e
  | r, t => -e
  | u, v => b
  | v, u => -b
  | _, _ => 0

namespace Data

variable (z : Data)

def raiseTwo (f : Axis → Axis → ℝ) (i j : Axis) : ℝ :=
  sum4 fun a => sum4 fun b => z.inv i a * z.inv j b * f a b

def volume : ℝ := Real.sqrt z.D * z.rad ^ 2 * z.s

/-- The block determinant is the product of the two two-dimensional determinants. -/
theorem volume_sq (h : z.Regular) :
    z.volume ^ 2 =
      -((z.g t t * z.g r r - z.g t r * z.g r t) * (z.g u u * z.g v v - z.g u v * z.g v u)) := by
  rw [volume, mul_pow, mul_pow, Real.sq_sqrt h.lorentz.le]
  simp only [D, g, block]
  ring

theorem raised_raw (e b : ℝ) :
    z.raiseTwo (skew e b) = skew ((z.it * z.F - z.ix ^ 2) * e) (z.iu * z.iv * b) := by
  funext i j
  cases i <;> cases j <;>
    simp only [raiseTwo, sum4, inv, block, skew, zero_mul, mul_zero, add_zero, zero_add] <;> ring

theorem raised (h : z.Regular) (e b : ℝ) :
    z.raiseTwo (skew e b) = skew (-e / z.D) (b / (z.rad ^ 4 * z.s ^ 2)) := by
  rw [z.raised_raw, z.det_inv h]
  have he : -1 / z.D * e = -e / z.D := by ring
  have hb : z.iu * z.iv * b = b / (z.rad ^ 4 * z.s ^ 2) := by
    unfold iu iv
    field_simp [h.radius.ne', h.polar]
  rw [he, hb]

/-- Covariant tensor `F_ia g^ab F_jb`. -/
def FF (f : Axis → Axis → ℝ) (i j : Axis) : ℝ :=
  z.trace fun a b => f i a * f j b

/-- Maxwell stress with gravitational coupling, in the SEED normalization. -/
def maxwellStress (αG : ℝ) (f : Axis → Axis → ℝ) (i j : Axis) : ℝ :=
  2 * αG * (z.FF f i j - z.g i j * z.trace (z.FF f) / 4)

theorem FF_eq (e b : ℝ) :
    z.FF (skew e b) = block (z.F * e ^ 2) (-z.ix * e ^ 2) (z.it * e ^ 2)
      (z.iv * b ^ 2) (z.iu * b ^ 2) := by
  funext i j
  cases i <;> cases j <;>
    simp only [FF, trace, skew, block, zero_mul, mul_zero, add_zero, zero_add] <;> ring

theorem trace_FF (h : z.Regular) (e P : ℝ) :
    z.trace (z.FF (skew e (P * z.s))) = 2 * (P ^ 2 / z.rad ^ 4 - e ^ 2 / z.D) := by
  rw [z.FF_eq]
  calc
    _ = 2 * (z.it * z.F - z.ix ^ 2) * e ^ 2 + 2 * z.iu * z.iv * (P * z.s) ^ 2 := by
      simp only [trace, block]
      ring
    _ = _ := by
      rw [z.det_inv h]
      unfold iu iv
      field_simp [h.radius.ne', h.polar, h.lorentz.ne']
      ring

theorem FF_charged (h : z.Regular) {e Q : ℝ} (P : ℝ) (he : e ^ 2 / z.D = Q ^ 2 / z.rad ^ 4) :
    z.FF (skew e (P * z.s)) =
      block (-(Q ^ 2 / z.rad ^ 4) * z.g t t) (-(Q ^ 2 / z.rad ^ 4) * z.g t r)
        (-(Q ^ 2 / z.rad ^ 4) * z.g r r) (P ^ 2 / z.rad ^ 2) (z.s ^ 2 * (P ^ 2 / z.rad ^ 2)) := by
  have h₁ : z.F * e ^ 2 = -(Q ^ 2 / z.rad ^ 4) * z.g t t := by
    rw [← he]
    simp only [F, g, block]
    ring
  have h₂ : -z.ix * e ^ 2 = -(Q ^ 2 / z.rad ^ 4) * z.g t r := by
    rw [← he]
    simp only [ix, g, block]
    ring
  have h₃ : z.it * e ^ 2 = -(Q ^ 2 / z.rad ^ 4) * z.g r r := by
    rw [← he]
    simp only [it, g, block]
    ring
  have h₄ : z.iv * (P * z.s) ^ 2 = P ^ 2 / z.rad ^ 2 := by
    unfold iv
    field_simp [h.radius.ne', h.polar]
  have h₅ : z.iu * (P * z.s) ^ 2 = z.s ^ 2 * (P ^ 2 / z.rad ^ 2) := by
    unfold iu
    ring
  rw [z.FF_eq, h₁, h₂, h₃, h₄, h₅]

set_option maxHeartbeats 500000 in
theorem stress_eq_source (h : z.Regular) (αG P : ℝ) {e Q : ℝ}
    (he : e ^ 2 / z.D = Q ^ 2 / z.rad ^ 4) :
    z.maxwellStress αG (skew e (P * z.s)) = z.source (αG * (Q ^ 2 + P ^ 2)) := by
  funext i j
  unfold maxwellStress
  rw [z.trace_FF h, he, z.FF_charged h P he]
  cases i <;> cases j <;> simp [source, g, block]
  all_goals field_simp [h.radius.ne']
  all_goals ring

end Data
end SeedCore.V5.B4Birk
