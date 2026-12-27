import SeedCore.V5.EYMH.B4BirkMetric
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual metric fields on the orbit space and their jets. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B4Birk

open Axis

abbrev Plane := ℝ × ℝ
abbrev Event := Plane × Plane

def et : Plane := (1, 0)
def er : Plane := (0, 1)

def Axis.dir : Axis → Event
  | t => (et, 0)
  | r => (er, 0)
  | u => (0, et)
  | v => (0, er)

theorem split_plane (v : Plane) : v = v.1 • et + v.2 • er := by
  ext <;> simp [et, er]

theorem dual_apply (l : Plane →L[ℝ] ℝ) (v : Plane) :
    l v = v.1 * l et + v.2 * l er := by
  calc
    l v = l (v.1 • et + v.2 • er) := congrArg l (split_plane v)
    _ = _ := by simp

theorem dual_zero (l : Plane →L[ℝ] ℝ) (ht : l et = 0) (hr : l er = 0) : l = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [dual_apply, ht, hr]
  simp

def jetAt (f : Plane → ℝ) (p : Plane) : Jet :=
  ⟨f p, fderiv ℝ f p et, fderiv ℝ f p er, fderiv ℝ (fderiv ℝ f) p et et,
    fderiv ℝ (fderiv ℝ f) p et er, fderiv ℝ (fderiv ℝ f) p er er⟩

/-- The non-angular entries of an areal metric are arbitrary functions of time and radius. -/
structure Areal where
  A : Plane → ℝ
  X : Plane → ℝ
  B : Plane → ℝ

namespace Areal

variable (m : Areal)

/-- Minus the determinant of the orbit-space block. -/
def D (p : Plane) : ℝ := m.A p * m.B p + m.X p ^ 2

/-- Invariant squared norm of the gradient of areal radius. -/
def F (p : Plane) : ℝ := m.A p / m.D p

def data (p : Plane) (θ : ℝ) : Data :=
  ⟨jetAt m.A p, jetAt m.X p, jetAt m.B p, p.2, θ⟩

def atEvent (x : Event) : Data := m.data x.1 x.2.1

def metric (i j : Axis) (x : Event) : ℝ :=
  block (-m.A x.1) (m.X x.1) (m.B x.1) (x.1.2 ^ 2)
    (x.1.2 ^ 2 * Real.sin x.2.1 ^ 2) i j

theorem metric_eq (i j : Axis) (x : Event) : m.metric i j x = (m.atEvent x).g i j := rfl

structure SmoothAt (p : Plane) : Prop where
  a : ContDiffAt ℝ 2 m.A p
  x : ContDiffAt ℝ 2 m.X p
  b : ContDiffAt ℝ 2 m.B p

/-- The open connected domain need not be a rectangle or simply connected. -/
structure RegularOn (U : Set Plane) : Prop where
  isOpen : IsOpen U
  connected : IsConnected U
  a : ContDiffOn ℝ 2 m.A U
  x : ContDiffOn ℝ 2 m.X U
  b : ContDiffOn ℝ 2 m.B U
  radius : ∀ p ∈ U, 0 < p.2
  lorentz : ∀ p ∈ U, 0 < m.D p

variable {m} {U : Set Plane} {p : Plane}

theorem RegularOn.smooth (h : m.RegularOn U) (hp : p ∈ U) : m.SmoothAt p :=
  ⟨h.a.contDiffAt (h.isOpen.mem_nhds hp), h.x.contDiffAt (h.isOpen.mem_nhds hp),
    h.b.contDiffAt (h.isOpen.mem_nhds hp)⟩

theorem RegularOn.point (h : m.RegularOn U) (hp : p ∈ U) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    (m.data p θ).Regular := ⟨h.radius p hp, h.lorentz p hp, hθ⟩

theorem SmoothAt.da (h : m.SmoothAt p) : DifferentiableAt ℝ m.A p :=
  h.a.differentiableAt (by norm_num)

theorem SmoothAt.dx (h : m.SmoothAt p) : DifferentiableAt ℝ m.X p :=
  h.x.differentiableAt (by norm_num)

theorem SmoothAt.db (h : m.SmoothAt p) : DifferentiableAt ℝ m.B p :=
  h.b.differentiableAt (by norm_num)

end Areal

theorem first_line {f : Plane → ℝ} {x : Event} (hf : ContDiffAt ℝ 2 f x.1) (i : Axis) :
    HasDerivAt (fun h : ℝ => f (x + h • i.dir).1) (fderiv ℝ f x.1 i.dir.1) 0 :=
  (hf.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt i.dir.1

theorem second_line {f : Plane → ℝ} {x : Event} (hf : ContDiffAt ℝ 2 f x.1)
    (i : Axis) (w : Plane) :
    HasDerivAt (fun h : ℝ => fderiv ℝ f (x + h • i.dir).1 w)
      (fderiv ℝ (fderiv ℝ f) x.1 i.dir.1 w) 0 := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ f) x.1 := hf.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt i.dir.1
  unfold HasLineDerivAt at hd
  simpa only [map_zero, add_zero] using! hd.clm_apply (hasDerivAt_const (0 : ℝ) w)

theorem snd_swap {f : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ 2 f p) :
    fderiv ℝ (fderiv ℝ f) p er et = fderiv ℝ (fderiv ℝ f) p et er :=
  hf.isSymmSndFDerivAt (by simp) er et

theorem radial_line (x : Event) (i : Axis) :
    HasDerivAt (fun h : ℝ => (x + h • i.dir).1.2) i.dir.1.2 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const i.dir.1.2).const_add x.1.2

theorem polar_line (x : Event) (i : Axis) :
    HasDerivAt (fun h : ℝ => (x + h • i.dir).2.1) i.dir.2.1 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const i.dir.2.1).const_add x.2.1

theorem block_deriv {a b d e f : ℝ → ℝ} {a' b' d' e' f' : ℝ}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (hd : HasDerivAt d d' 0)
    (he : HasDerivAt e e' 0) (hf : HasDerivAt f f' 0) (i j : Axis) :
    HasDerivAt (fun h => block (a h) (b h) (d h) (e h) (f h) i j)
      (block a' b' d' e' f' i j) 0 := by
  cases i <;> cases j <;> first | exact ha | exact hb | exact hd | exact he | exact hf |
    exact hasDerivAt_const _ _

theorem block_congr {a b d e f a' b' d' e' f' : ℝ} {i j : Axis}
    (ha : a = a') (hb : b = b') (hd : d = d') (he : e = e') (hf : f = f') :
    block a b d e f i j = block a' b' d' e' f' i j := by
  rw [ha, hb, hd, he, hf]

end SeedCore.V5.B4Birk

/-! Verification of the first and second coordinate derivatives used by the curvature. -/

namespace SeedCore.V5.B4Birk.Areal

open Axis Filter Topology

variable {m : Areal} {x : Event}

theorem shift_deriv {f : ℝ → ℝ} {a b : ℝ} (h : HasDerivAt f a 0) (e : b = a) :
    HasDerivAt f b 0 := e.symm ▸ h

/-- All 64 first derivatives, with their existence. -/
theorem metric_deriv (h : m.SmoothAt x.1) (i j k : Axis) :
    HasLineDerivAt ℝ (m.metric j k) ((m.atEvent x).dg i j k) x i.dir := by
  have hr := (radial_line x i).pow 2
  have hs := (polar_line x i).sin.pow 2
  unfold HasLineDerivAt
  refine shift_deriv (block_deriv (first_line (x := x) h.a i).neg
    (first_line (x := x) h.x i) (first_line (x := x) h.b i) hr (hr.mul hs) j k) ?_
  cases i <;> simp [atEvent, data, Data.dg, Data.s, Data.c, jetAt, dir, et, er]
  apply block_congr <;> ring

/-- All 256 second derivatives, including the two orders of mixed differentiation. -/
theorem dg_deriv (h : m.SmoothAt x.1) (i l j k : Axis) :
    HasLineDerivAt ℝ (fun y => (m.atEvent y).dg l j k)
      ((m.atEvent x).ddg i l j k) x i.dir := by
  have hr := radial_line x i
  have hu := polar_line x i
  have hz := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  unfold HasLineDerivAt
  cases l
  · refine shift_deriv (block_deriv (second_line (x := x) h.a i et).neg
      (second_line (x := x) h.x i et) (second_line (x := x) h.b i et) hz hz j k) ?_
    cases i <;> simp [atEvent, data, Data.ddg, jetAt, dir, snd_swap h.a, snd_swap h.x,
      snd_swap h.b]
  · have hd := hr.const_mul 2
    refine shift_deriv (block_deriv (second_line (x := x) h.a i er).neg
      (second_line (x := x) h.x i er) (second_line (x := x) h.b i er) hd
      (hd.mul (hu.sin.pow 2)) j k) ?_
    cases i <;> simp [atEvent, data, Data.ddg, Data.s, Data.c, jetAt, dir, et, er]
    apply block_congr <;> ring
  · have hd := (((hr.pow 2).const_mul 2).mul hu.sin).mul hu.cos
    refine shift_deriv (block_deriv hz hz hz hz hd j k) ?_
    cases i <;> simp [atEvent, data, Data.ddg, Data.s, Data.c, dir, et, er]
    all_goals apply block_congr <;> ring
  · cases i <;> exact block_deriv hz hz hz hz hz j k

/-- A direct link between the Hessian entries and iterated coordinate derivatives
of the original metric functions throughout the chart. -/
theorem metric_deriv₂ {U : Set Plane} (h : m.RegularOn U) (hx : x.1 ∈ U)
    (i l j k : Axis) :
    HasLineDerivAt ℝ (fun y => lineDeriv ℝ (m.metric j k) y l.dir)
      ((m.atEvent x).ddg i l j k) x i.dir := by
  apply (dg_deriv (x := x) (h.smooth hx) i l j k).congr_of_eventuallyEq
  have hev : ∀ᶠ y : Event in 𝓝 x, y.1 ∈ U :=
    continuousAt_fst.eventually (h.isOpen.mem_nhds hx)
  filter_upwards [hev] with y hy
  exact (metric_deriv (x := y) (h.smooth hy) l j k).lineDeriv

end SeedCore.V5.B4Birk.Areal
