import SeedCore.V5.EYMH.B4MetricRadial
import SeedCore.V5.EYMH.B4MetricMaxwell

/-!
The actual coordinate Jacobian, and the pullbacks of covariant fields,
contravariant densities and contravariant currents.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

theorem pd_coord (x : Point) (i j : Ix) :
    pd j (fun y => y i) x = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    simp [pd, trace_fn]
  · simp only [pd, trace_fn, Function.update_of_ne he, ite_eq_right he, deriv_const]

theorem radialMap_jacobian {R : ℝ → ℝ} {x : Point} (h : DifferentiableAt ℝ R (x 1))
    (i j : Ix) :
    pd j (fun y => radialMap R y i) x = jac (deriv R (x 1)) i j := by
  rw [pd_radialMap h (diff_coord i (radialMap R x)) j, pd_coord, jac, Matrix.diagonal_apply]
  by_cases he : i = j
  · subst j
    simp
  · simp [he]

def pull (R : ℝ → ℝ) (F : Tensor) : Tensor :=
  fun x => covariant (deriv R (x 1)) (F (radialMap R x))

def pullWeight (R : ℝ → ℝ) (T : Tensor) : Tensor :=
  fun x => weighted (deriv R (x 1)) (T (radialMap R x))

def pullCurrent (R : ℝ → ℝ) (J : Current) : Current :=
  fun x i => J (radialMap R x) i / factor (deriv R (x 1)) i

theorem pull_skew {R : ℝ → ℝ} {x : Point} (h : RadialRegular R (x 1))
    {F : Tensor} (hs : ∀ᶠ y in 𝓝 (radialMap R x), Skew (F y)) :
    ∀ᶠ y in 𝓝 x, Skew (pull R F y) := by
  filter_upwards [(radialMap_cont (x := x) h.diff.continuousAt).tendsto.eventually hs] with y hy
  exact covariant_skew _ hy

theorem diff_factor {R : ℝ → ℝ} {x : Point} (h : RadialRegular R (x 1)) (i : Ix) :
    Diff (fun y => factor (deriv R (y 1)) i) x := by
  by_cases hi : i = 1
  · simp only [factor, ite_eq_left hi]
    exact diff_radial_factor h.second
  · simp only [factor, ite_eq_right hi]
    exact diff_const _ _

theorem pull_diff_iff {R : ℝ → ℝ} {x : Point} (h : RadialRegular R (x 1)) (F : Tensor) :
    TensorDiff (pull R F) x ↔ TensorDiff F (radialMap R x) := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hw := (diff_factor h i).mul (diff_factor h j)
  have hn := mul_pos (factor_pos h.pos i) (factor_pos h.pos j)
  exact (diff_mul_iff hw hn.ne').trans (diff_radialMap_iff h (fun y => F y i j))

theorem pullWeight_diff_iff {R : ℝ → ℝ} {x : Point} (h : RadialRegular R (x 1)) (T : Tensor) :
    TensorDiff (pullWeight R T) x ↔ TensorDiff T (radialMap R x) := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hw := (diff_factor h i).mul (diff_factor h j)
  have hn := mul_pos (factor_pos h.pos i) (factor_pos h.pos j)
  have hd : Diff (fun y => deriv R (y 1)) x := diff_radial_factor h.second
  exact (diff_mul_iff (hd.div hw hn.ne') (div_pos h.pos hn).ne').trans
    (diff_radialMap_iff h (fun y => T y i j))

end SeedCore.V5.B4Metric
