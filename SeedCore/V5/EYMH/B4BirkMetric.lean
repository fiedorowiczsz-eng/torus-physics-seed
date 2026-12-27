import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Coordinate curvature for a general spherical areal chart. The base block is
`[-A, X; X, B]`. Neither orthogonality of the coordinates nor a stationary
coefficient is assumed. The second derivative data are related to the actual
Fréchet derivatives of all sixteen entries in B4BirkDerivatives.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

inductive Axis where
  | t | r | u | v
  deriving DecidableEq

open Axis

/-- Two-jet in the two orbit-space coordinates, in the order time, radius. -/
structure Jet where
  val : ℝ
  dt : ℝ
  dr : ℝ
  dtt : ℝ
  dtr : ℝ
  drr : ℝ

/-- Angular coordinate `u` is colatitude, `v` is azimuth. -/
structure Data where
  A : Jet
  X : Jet
  B : Jet
  rad : ℝ
  ang : ℝ

/-- Sparse symmetric coordinate matrix. -/
def block (tt tr rr uu vv : ℝ) : Axis → Axis → ℝ
  | t, t => tt
  | t, r | r, t => tr
  | r, r => rr
  | u, u => uu
  | v, v => vv
  | _, _ => 0

def sum4 (f : Axis → ℝ) : ℝ := f t + f r + f u + f v

namespace Data

variable (z : Data)

def s : ℝ := Real.sin z.ang
def c : ℝ := Real.cos z.ang
def D : ℝ := z.A.val * z.B.val + z.X.val ^ 2
def it : ℝ := -z.B.val / z.D
def ix : ℝ := z.X.val / z.D
def F : ℝ := z.A.val / z.D
def iu : ℝ := 1 / z.rad ^ 2
def iv : ℝ := 1 / (z.rad ^ 2 * z.s ^ 2)

/-- The hypotheses here are strictly pointwise, including at a possible
zero of `gʳʳ` in a nondiagonal Lorentzian chart. -/
structure Regular : Prop where
  radius : 0 < z.rad
  lorentz : 0 < z.D
  polar : z.s ≠ 0

def g : Axis → Axis → ℝ :=
  block (-z.A.val) z.X.val z.B.val (z.rad ^ 2) (z.rad ^ 2 * z.s ^ 2)

def inv : Axis → Axis → ℝ := block z.it z.ix z.F z.iu z.iv

theorem inverse_metric (h : z.Regular) (i j : Axis) :
    sum4 (fun k => z.inv i k * z.g k j) = if i = j then 1 else 0 := by
  have hd := h.lorentz.ne'
  have hr := h.radius.ne'
  have hs := h.polar
  cases i <;> cases j <;> simp [sum4, inv, g, block, it, ix, F, iu, iv]
  all_goals field_simp
  all_goals unfold D; ring

/-- One complete contraction with the inverse metric, omitting its zero terms. -/
def trace (f : Axis → Axis → ℝ) : ℝ :=
  z.it * f t t + z.ix * (f t r + f r t) + z.F * f r r +
    z.iu * f u u + z.iv * f v v

theorem trace_eq (f : Axis → Axis → ℝ) :
    z.trace f = sum4 (fun i => sum4 (fun j => z.inv i j * f i j)) := by
  simp [trace, sum4, inv, block]
  ring

theorem trace_swap (f : Axis → Axis → ℝ) :
    z.trace (fun i j => f j i) = z.trace f := by
  simp only [trace, add_comm (f r t)]

/-- Coordinate first derivatives, with differentiation index first. -/
def dg : Axis → Axis → Axis → ℝ
  | t => block (-z.A.dt) z.X.dt z.B.dt 0 0
  | r => block (-z.A.dr) z.X.dr z.B.dr (2 * z.rad) (2 * z.rad * z.s ^ 2)
  | u => block 0 0 0 0 (2 * z.rad ^ 2 * z.s * z.c)
  | v => block 0 0 0 0 0

/-- Coordinate Hessians, with differentiation indices first. -/
def ddg : Axis → Axis → Axis → Axis → ℝ
  | t, t => block (-z.A.dtt) z.X.dtt z.B.dtt 0 0
  | t, r | r, t => block (-z.A.dtr) z.X.dtr z.B.dtr 0 0
  | r, r => block (-z.A.drr) z.X.drr z.B.drr 2 (2 * z.s ^ 2)
  | r, u | u, r => block 0 0 0 0 (4 * z.rad * z.s * z.c)
  | u, u => block 0 0 0 0 (2 * z.rad ^ 2 * (z.c ^ 2 - z.s ^ 2))
  | _, _ => block 0 0 0 0 0

theorem g_swap (i j : Axis) : z.g i j = z.g j i := by
  cases i <;> cases j <;> rfl

theorem dg_swap (i j k : Axis) : z.dg i j k = z.dg i k j := by
  cases i <;> cases j <;> cases k <;> rfl

theorem ddg_swap (i j k l : Axis) : z.ddg i j k l = z.ddg j i k l := by
  cases i <;> cases j <;> rfl

theorem ddg_swap_last (i j k l : Axis) : z.ddg i j k l = z.ddg i j l k := by
  have hb (a b d e f : ℝ) : block a b d e f k l = block a b d e f l k := by
    cases k <;> cases l <;> rfl
  cases i <;> cases j <;> apply hb

/-- Christoffel symbols of the first kind. The lowered output index is first. -/
def C (i j k : Axis) : ℝ := (z.dg j i k + z.dg k i j - z.dg i j k) / 2

theorem C_swap (i j k : Axis) : z.C i j k = z.C i k j := by
  unfold C
  rw [z.dg_swap i j k, add_comm (z.dg j i k)]

/-- Product of two Christoffel symbols with their first indices contracted. -/
def CC (a b c d : Axis) : ℝ := z.trace fun i j => z.C i a b * z.C j c d

theorem CC_swap (a b c d : Axis) : z.CC a b c d = z.CC c d a b := by
  unfold CC
  rw [← z.trace_swap]
  simp only [mul_comm]

/-- All indices down. Sign convention `Ric_bd = g^ac R_abcd`. -/
def R (a b c d : Axis) : ℝ :=
  (z.ddg b c a d + z.ddg a d b c - z.ddg a c b d - z.ddg b d a c) / 2 +
    z.CC a d b c - z.CC a c b d

theorem R_last (a b c d : Axis) : z.R a b c d = -z.R a b d c := by
  unfold R
  ring

theorem R_first (a b c d : Axis) : z.R a b c d = -z.R b a c d := by
  unfold R
  rw [z.CC_swap a d b c, z.CC_swap a c b d]
  ring

theorem R_pair (a b c d : Axis) : z.R a b c d = z.R c d a b := by
  unfold R
  rw [z.ddg_swap b c, z.ddg_swap a d, z.ddg_swap a c, z.ddg_swap b d,
    z.ddg_swap_last c b a d, z.ddg_swap_last d a b c,
    z.ddg_swap_last c a b d, z.ddg_swap_last d b a c,
    z.CC_swap a d b c]
  unfold CC
  simp only [z.C_swap _ b c, z.C_swap _ a d, z.C_swap _ a c, z.C_swap _ b d]
  ring

@[simp] theorem R_refl (a b c : Axis) : z.R a a b c = 0 := by
  linarith only [z.R_first a a b c]

@[simp] theorem R_refl_last (a b c : Axis) : z.R a b c c = 0 := by
  linarith only [z.R_last a b c c]

def ric (i j : Axis) : ℝ := z.trace fun a b => z.R a i b j

theorem ric_swap (i j : Axis) : z.ric i j = z.ric j i := by
  unfold ric
  rw [← z.trace_swap]
  simp only [z.R_pair _ i _ j]

def scalar : ℝ := z.trace z.ric

def einstein (i j : Axis) : ℝ := z.ric i j - z.scalar / 2 * z.g i j

end Data
end SeedCore.V5.B4Birk
