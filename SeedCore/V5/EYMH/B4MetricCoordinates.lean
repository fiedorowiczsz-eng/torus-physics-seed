import SeedCore.V5.EYMH.B4MetricTensor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Coordinate calculus on open subsets of ℝ⁴.  Differentiability below means
existence of all coordinate derivatives at a point.  Local equalities suffice
for replacing fields under these derivatives.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

abbrev Point := Ix → ℝ
abbrev Tensor := Point → Mat
abbrev Current := Point → Ix → ℝ

def sine (x : Point) : ℝ := Real.sin (x 2)

def Polar (x : Point) : Prop := 0 < x 1 ∧ 0 < sine x

theorem radius_tendsto (x : Point) :
    Tendsto (fun y : Point => y 1) (𝓝 x) (𝓝 (x 1)) :=
  (show Continuous (fun y : Point => y 1) from continuous_apply 1).tendsto x

theorem Polar.near {x : Point} (h : Polar x) : ∀ᶠ y in 𝓝 x, Polar y := by
  have ht : Continuous (fun y : Point => y 2) := continuous_apply 2
  have hc : Continuous sine := Real.differentiable_sin.continuous.comp ht
  exact ((radius_tendsto x).eventually (lt_mem_nhds h.1)).and
    (hc.tendsto x |>.eventually (lt_mem_nhds h.2))

/-- The coordinate trace replaces the i-th entry by a real variable. -/
def traceAt (i : Ix) (f : Point → ℝ) (x : Point) : ℝ → ℝ :=
  fun u => f (Function.update x i u)

theorem trace_fn (i : Ix) (f : Point → ℝ) (x : Point) :
    traceAt i f x = fun t => f (Function.update x i t) := rfl

/-- Coordinate derivative, with the other three coordinates held fixed. -/
def pd (i : Ix) (f : Point → ℝ) (x : Point) : ℝ := deriv (traceAt i f x) (x i)

def Diff (f : Point → ℝ) (x : Point) : Prop :=
  ∀ i : Ix, DifferentiableAt ℝ (traceAt i f x) (x i)

def TensorDiff (F : Tensor) (x : Point) : Prop :=
  ∀ i j : Ix, Diff (fun y => F y i j) x

theorem update_tendsto (x : Point) (i : Ix) :
    Tendsto (fun u => Function.update x i u) (𝓝 (x i)) (𝓝 x) := by
  have hc : Continuous (fun u => Function.update x i u) := continuous_const.update i continuous_id
  simpa only [Function.update_eq_self] using hc.tendsto (x i)

theorem trace_congr {f g : Point → ℝ} {x : Point} (h : f =ᶠ[𝓝 x] g) (i : Ix) :
    traceAt i f x =ᶠ[𝓝 (x i)] traceAt i g x := h.comp_tendsto (update_tendsto x i)

theorem pd_congr {f g : Point → ℝ} {x : Point} (h : f =ᶠ[𝓝 x] g) (i : Ix) :
    pd i f x = pd i g x := (trace_congr h i).deriv_eq

theorem diff_congr {f g : Point → ℝ} {x : Point} (h : f =ᶠ[𝓝 x] g) :
    Diff f x ↔ Diff g x := forall_congr' fun i => (trace_congr h i).differentiableAt_iff

theorem component_congr {F G : Tensor} {x : Point} (h : F =ᶠ[𝓝 x] G) (j k : Ix) :
    (fun y => F y j k) =ᶠ[𝓝 x] (fun y => G y j k) := by
  filter_upwards [h] with y hy using congrArg (fun m : Mat => m j k) hy

theorem tensorDiff_congr {F G : Tensor} {x : Point} (h : F =ᶠ[𝓝 x] G) :
    TensorDiff F x ↔ TensorDiff G x :=
  forall_congr' fun j => forall_congr' fun k => diff_congr (component_congr h j k)

@[simp] theorem pd_const (i : Ix) (c : ℝ) (x : Point) :
    pd i (fun _ => c) x = 0 := deriv_const _ _

@[simp] theorem pd_neg (i : Ix) (f : Point → ℝ) (x : Point) :
    pd i (fun y => -f y) x = -pd i f x := deriv.neg

theorem diff_const (c : ℝ) (x : Point) : Diff (fun _ => c) x :=
  fun _ => differentiableAt_const _

theorem diff_coord (j : Ix) (x : Point) : Diff (fun y => y j) x := by
  intro i
  by_cases h : j = i
  · have ht : traceAt i (fun y => y j) x = id := by
      funext u
      change Function.update x i u j = u
      rw [Function.update_apply, ite_eq_left h]
    rw [ht]
    exact differentiableAt_id
  · have ht : traceAt i (fun y => y j) x = fun _ => x j := by
      funext u
      change Function.update x i u j = x j
      rw [Function.update_apply, ite_eq_right h]
    rw [ht]
    exact differentiableAt_const _

theorem diff_sine (x : Point) : Diff sine x :=
  fun i => (diff_coord 2 x i).sin

theorem Diff.neg {f : Point → ℝ} {x : Point} (h : Diff f x) : Diff (fun y => -f y) x :=
  fun i => (h i).neg

theorem Diff.mul {f g : Point → ℝ} {x : Point} (hf : Diff f x) (hg : Diff g x) :
    Diff (fun y => f y * g y) x := fun i => (hf i).mul (hg i)

theorem Diff.pow {f : Point → ℝ} {x : Point} (h : Diff f x) (n : ℕ) :
    Diff (fun y => f y ^ n) x := fun i => (h i).pow n

theorem Diff.div {f g : Point → ℝ} {x : Point} (hf : Diff f x) (hg : Diff g x)
    (hne : g x ≠ 0) : Diff (fun y => f y / g y) x := by
  intro i
  exact (hf i).div (hg i) (by simpa only [traceAt, Function.update_eq_self] using hne)

theorem diff_mul_iff {a f : Point → ℝ} {x : Point} (ha : Diff a x) (hne : a x ≠ 0) :
    Diff (fun y => a y * f y) x ↔ Diff f x := by
  refine ⟨?_, fun hf => ha.mul hf⟩
  intro h i
  have hn : traceAt i a x (x i) ≠ 0 := by
    simpa only [traceAt, Function.update_eq_self] using hne
  have he : (fun t => traceAt i (fun y => a y * f y) x t / traceAt i a x t) =ᶠ[𝓝 (x i)]
      traceAt i f x := by
    filter_upwards [(ha i).continuousAt.eventually_ne hn] with t ht
    exact mul_div_cancel_left₀ _ ht
  exact he.differentiableAt_iff.mp ((h i).div (ha i) hn)

end SeedCore.V5.B4Metric
