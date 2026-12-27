import SeedCore.V5.EYMH.B4MetricPull

/-!
Covariance of the two differential operators under radial reparametrization.
A radial derivative in an exterior derivative never differentiates a radial
covector factor.  In a row divergence it differentiates a component for which
the Jacobian determinant cancels, or an identically zero diagonal entry.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

theorem pd_pull {R : ℝ → ℝ} {x : Point} {F : Tensor} (h : RadialRegular R (x 1))
    (hf : TensorDiff F (radialMap R x)) (i j k : Ix) (hij : i ≠ j) (hik : i ≠ k) :
    pd i (fun y => pull R F y j k) x =
      factor (deriv R (x 1)) i * factor (deriv R (x 1)) j * factor (deriv R (x 1)) k *
        pd i (fun y => F y j k) (radialMap R x) := by
  let a := fun q => factor (deriv R q) j * factor (deriv R q) k
  let v := fun y => F (radialMap R y) j k
  have he : pd i (fun y => a (y 1) * v y) x = a (x 1) * pd i v x := by
    by_cases hi : i = 1
    · subst i
      simp only [a, factor, ite_eq_right hij.symm, ite_eq_right hik.symm, one_mul]
    · exact pd_nonradial hi a v x
  change pd i (fun y => a (y 1) * v y) x = _
  rw [he]
  dsimp only [v, a]
  rw [pd_radialMap h.diff (hf j k)]
  ring

theorem exterior_pull {R : ℝ → ℝ} {x : Point} {F : Tensor} (h : RadialRegular R (x 1))
    (hf : TensorDiff F (radialMap R x)) (i j k : Ix) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    exterior (pull R F) x i j k =
      factor (deriv R (x 1)) i * factor (deriv R (x 1)) j * factor (deriv R (x 1)) k *
        exterior F (radialMap R x) i j k := by
  unfold exterior
  rw [pd_pull h hf i j k hij hki.symm, pd_pull h hf j k i hjk hij.symm,
    pd_pull h hf k i j hki hjk.symm]
  ring

theorem closed_pull_iff {R : ℝ → ℝ} {x : Point} {F : Tensor} (h : RadialRegular R (x 1))
    (hs : ∀ᶠ y in 𝓝 (radialMap R x), Skew (F y)) (hf : TensorDiff F (radialMap R x)) :
    ClosedAt (pull R F) x ↔ ClosedAt F (radialMap R x) := by
  have he (i j k : Ix) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
      exterior (pull R F) x i j k = 0 ↔ exterior F (radialMap R x) i j k = 0 := by
    have hp := mul_pos (mul_pos (factor_pos h.pos i) (factor_pos h.pos j)) (factor_pos h.pos k)
    rw [exterior_pull h hf i j k hij hjk hki, mul_eq_zero, or_iff_right hp.ne']
  rw [closed_iff_four (pull_skew h hs), closed_iff_four hs,
    he 1 2 3 (by decide) (by decide) (by decide), he 0 2 3 (by decide) (by decide) (by decide),
    he 0 3 1 (by decide) (by decide) (by decide), he 0 1 2 (by decide) (by decide) (by decide)]

theorem pd_pullWeight {R : ℝ → ℝ} {x : Point} {T : Tensor} (h : RadialRegular R (x 1))
    (hs : ∀ᶠ y in 𝓝 (radialMap R x), Skew (T y)) (ht : TensorDiff T (radialMap R x))
    (i j : Ix) :
    pd j (fun y => pullWeight R T y i j) x =
      deriv R (x 1) / factor (deriv R (x 1)) i * pd j (fun y => T y i j) (radialMap R x) := by
  by_cases hj : j = 1
  · subst j
    have he : (fun y => pullWeight R T y i 1) =ᶠ[𝓝 x] fun y => T (radialMap R y) i 1 := by
      filter_upwards [(radius_tendsto x).eventually h.eventually_pos,
        (radialMap_cont (x := x) h.diff.continuousAt).tendsto.eventually hs] with y hp hsy
      by_cases hi : i = 1
      · subst i
        simp [pullWeight, weighted, hsy.diag]
      · simp [pullWeight, weighted, factor, hi, hp.ne']
    rw [pd_congr he, pd_radialMap h.diff (ht i 1)]
    by_cases hi : i = 1
    · subst i
      have hz : (fun y => T y 1 1) =ᶠ[𝓝 (radialMap R x)] fun _ => 0 := by
        filter_upwards [hs] with y hy using hy.diag 1
      rw [pd_congr hz, pd_const, mul_zero, mul_zero]
    · simp [factor, hi]
  · let a := fun q => deriv R q / (factor (deriv R q) i * factor (deriv R q) j)
    change pd j (fun y => a (y 1) * T (radialMap R y) i j) x = _
    rw [pd_nonradial hj a (fun y => T (radialMap R y) i j), pd_radialMap h.diff (ht i j)]
    simp [a, factor, hj]

theorem divFour_pullWeight {R : ℝ → ℝ} {x : Point} {T : Tensor} (h : RadialRegular R (x 1))
    (hs : ∀ᶠ y in 𝓝 (radialMap R x), Skew (T y)) (ht : TensorDiff T (radialMap R x))
    (i : Ix) :
    divFour (pullWeight R T) x i =
      deriv R (x 1) / factor (deriv R (x 1)) i * divFour T (radialMap R x) i := by
  unfold divFour
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => pd_pullWeight h hs ht i j

end SeedCore.V5.B4Metric
