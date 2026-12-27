import SeedCore.V5.EYMH.B4MetricCoordinates
import SeedCore.V5.EYMH.B4MetricJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
Coordinate calculus for r = R(q).  The map is orientation preserving and
locally invertible.  The second derivative enters only to transport regularity
of every component, including those absent from the differential equations.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

def radialMap (R : ℝ → ℝ) (x : Point) : Point := Function.update x 1 (R (x 1))

@[simp] theorem radialMap_one (R : ℝ → ℝ) (x : Point) : radialMap R x 1 = R (x 1) :=
  by rw [radialMap, Function.update_apply, ite_eq_left rfl]

theorem radialMap_other (R : ℝ → ℝ) (x : Point) {i : Ix} (hi : i ≠ 1) :
    radialMap R x i = x i := by rw [radialMap, Function.update_apply, ite_eq_right hi]

@[simp] theorem sine_radialMap (R : ℝ → ℝ) (x : Point) : sine (radialMap R x) = sine x := by
  unfold sine
  rw [radialMap_other R x (by decide : (2 : Ix) ≠ 1)]

theorem radialMap_inverse {R P : ℝ → ℝ} {x : Point} (h : P (R (x 1)) = x 1) :
    radialMap P (radialMap R x) = x := by
  rw [radialMap, radialMap_one, h, radialMap, Function.update_idem, Function.update_eq_self]

theorem radialMap_cont {R : ℝ → ℝ} {x : Point} (h : ContinuousAt R (x 1)) :
    ContinuousAt (radialMap R) x := by
  have hc : ContinuousAt (fun y : Point => R (y 1)) x :=
    h.tendsto.comp (radius_tendsto x)
  exact continuousAt_id.update 1 hc

theorem trace_radial (R : ℝ → ℝ) (f : Point → ℝ) (x : Point) :
    traceAt 1 (fun y => f (radialMap R y)) x = traceAt 1 f (radialMap R x) ∘ R := by
  funext t
  simp only [traceAt, radialMap, Function.update_self, Function.update_idem, Function.comp_apply]

theorem trace_other (R : ℝ → ℝ) (f : Point → ℝ) (x : Point) {i : Ix} (hi : i ≠ 1) :
    traceAt i (fun y => f (radialMap R y)) x = traceAt i f (radialMap R x) := by
  funext t
  simp only [traceAt, radialMap, Function.update_of_ne (Ne.symm hi)]
  rw [Function.update_comm hi]

theorem diff_radialMap {R : ℝ → ℝ} {f : Point → ℝ} {x : Point}
    (h : DifferentiableAt ℝ R (x 1)) (hf : Diff f (radialMap R x)) :
    Diff (fun y => f (radialMap R y)) x := by
  intro i
  have hi := hf i
  by_cases he : i = 1
  · subst i
    rw [radialMap_one] at hi
    rw [trace_radial]
    exact hi.comp (x 1) h
  · rw [radialMap_other R x he] at hi
    rw [trace_other R f x he]
    exact hi

theorem pd_radialMap {R : ℝ → ℝ} {f : Point → ℝ} {x : Point}
    (h : DifferentiableAt ℝ R (x 1)) (hf : Diff f (radialMap R x)) (i : Ix) :
    pd i (fun y => f (radialMap R y)) x =
      factor (deriv R (x 1)) i * pd i f (radialMap R x) := by
  unfold pd
  by_cases he : i = 1
  · subst i
    have hi := hf 1
    rw [radialMap_one] at hi
    rw [trace_radial, radialMap_one, deriv_comp _ hi h, factor, ite_eq_left rfl, mul_comm]
  · rw [trace_other R f x he, radialMap_other R x he, factor, ite_eq_right he, one_mul]

theorem pd_nonradial {i : Ix} (hi : i ≠ 1) (a : ℝ → ℝ) (f : Point → ℝ) (x : Point) :
    pd i (fun y => a (y 1) * f y) x = a (x 1) * pd i f x := by
  simp only [pd, trace_fn, Function.update_of_ne (Ne.symm hi), deriv_const_mul_field]

theorem diff_radial_factor {a : ℝ → ℝ} {x : Point} (ha : DifferentiableAt ℝ a (x 1)) :
    Diff (fun y => a (y 1)) x := by
  intro i
  by_cases hi : i = 1
  · subst i
    simpa only [trace_fn, Function.update_self] using ha
  · simp only [trace_fn, Function.update_of_ne (Ne.symm hi)]
    exact differentiableAt_const _

structure RadialRegular (R : ℝ → ℝ) (q : ℝ) : Prop where
  strict : HasStrictDerivAt R (deriv R q) q
  pos : 0 < deriv R q
  second : DifferentiableAt ℝ (deriv R) q

theorem RadialRegular.diff {R : ℝ → ℝ} {q : ℝ} (h : RadialRegular R q) :
    DifferentiableAt ℝ R q := h.strict.hasDerivAt.differentiableAt

theorem RadialRegular.eventually_pos {R : ℝ → ℝ} {q : ℝ} (h : RadialRegular R q) :
    ∀ᶠ t in 𝓝 q, 0 < deriv R t :=
  continuousAt_const.eventually_lt h.second.continuousAt h.pos

/-- The reverse direction follows by a local inverse, so component regularity
on the transformed side is not an extra assumption. -/
theorem diff_radialMap_iff {R : ℝ → ℝ} {x : Point} (h : RadialRegular R (x 1))
    (f : Point → ℝ) : Diff (fun y => f (radialMap R y)) x ↔ Diff f (radialMap R x) := by
  refine ⟨?_, diff_radialMap h.diff⟩
  intro hf
  let P := h.strict.localInverse R (deriv R (x 1)) (x 1) h.pos.ne'
  have hl : ∀ᶠ t in 𝓝 (x 1), P (R t) = t := h.strict.eventually_left_inverse h.pos.ne'
  have hr : ∀ᶠ t in 𝓝 (R (x 1)), R (P t) = t := h.strict.eventually_right_inverse h.pos.ne'
  have hi : DifferentiableAt ℝ P (radialMap R x 1) := by
    rw [radialMap_one]
    exact (h.strict.to_localInverse h.pos.ne').hasDerivAt.differentiableAt
  have hp : Diff (fun z => f (radialMap R z)) (radialMap P (radialMap R x)) := by
    rw [radialMap_inverse hl.self_of_nhds]
    exact hf
  have he : (fun y => f (radialMap R (radialMap P y))) =ᶠ[𝓝 (radialMap R x)] f := by
    rw [← radialMap_one R x] at hr
    filter_upwards [(radius_tendsto (radialMap R x)).eventually hr] with y hy
    exact congrArg f (radialMap_inverse hy)
  exact (diff_congr he).mp (diff_radialMap hi hp)

end SeedCore.V5.B4Metric
