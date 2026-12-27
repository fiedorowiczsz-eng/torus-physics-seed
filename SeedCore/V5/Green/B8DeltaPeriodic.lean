import SeedCore.V5.Green.B8DeltaStencil
import SeedCore.V5.Green.B8DeltaSymmetry
import Mathlib.Algebra.Ring.Periodic

/-!
Arbitrary classical periodic potentials in physical coordinates. Periodicity
is required separately along each of the three Euclidean basis vectors.
No values or derivatives are prescribed at the seams.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge InnerProductSpace Laplacian Metric

namespace SeedCore.V5.B8Delta

variable {F : Type*} {L h M : ℝ} {k : ℕ} {φ : R3 → ℝ}

/-- The standard periods of the cube with side L. -/
def cubePeriodic (L : ℝ) (f : R3 → F) : Prop :=
  ∀ a : Fin 3, Function.Periodic f (L • axes a)

theorem cubePeriodic.translate {f : R3 → F} (hp : cubePeriodic L f) (y : R3) :
    cubePeriodic L (fun x ↦ f (x + y)) := fun a ↦ (hp a).add_const y

theorem cubePeriodic.derivative (hp : cubePeriodic L φ) (n : ℕ) :
    cubePeriodic L (iteratedFDeriv ℝ n φ) := by
  intro a x
  rw [← iteratedFDeriv_comp_add_right, (hp a).funext]

theorem cubePeriodic.representative {f : R3 → F} (hp : cubePeriodic L f) (hL : 0 < L)
    (x : R3) : ∃ y ∈ closedBall (0 : R3) (2 * L), f y = f x := by
  let m := fun a ↦ ⌊x a / L⌋
  let v := fun a ↦ m a • (L • axes a)
  let y := x - (v 0 + v 1 + v 2)
  have he : f y = f x :=
    (((hp 0).zsmul (m 0)).add_period ((hp 1).zsmul (m 1)) |>.add_period
      ((hp 2).zsmul (m 2))).sub_eq x
  refine ⟨y, ?_, he⟩
  have ha (a : Fin 3) : y a = x a - (m a : ℝ) * L := by
    fin_cases a <;> simp [y, v, axes, zsmul_eq_mul]
  have hsq : ‖y‖ ^ 2 ≤ 3 * L ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _a : Fin 3, L ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have h₁ : (m a : ℝ) * L ≤ x a := (le_div_iff₀ hL).mp (Int.floor_le _)
        have h₂ : x a < ((m a : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
        rw [ha]
        exact pow_le_pow_left₀ (sub_nonneg.mpr h₁) (by linarith) 2
      _ = _ := by simp [nsmul_eq_mul]
  rw [mem_closedBall, dist_zero_right]
  nlinarith

theorem cubePeriodic.derivative_bound (hp : cubePeriodic L φ) (hL : 0 < L)
    (hφ : ContDiff ℝ 4 φ) {n : ℕ} (hn : n ≤ 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ n φ x‖ ≤ B := by
  have hd := hφ.continuous_iteratedFDeriv (m := n) (by exact_mod_cast hn)
  obtain ⟨B, hb⟩ := (isCompact_closedBall (0 : R3) (2 * L)).exists_bound_of_continuousOn
    hd.continuousOn
  have he (x : R3) : ‖iteratedFDeriv ℝ n φ x‖ ≤ B := by
    obtain ⟨y, hy, hv⟩ := (hp.derivative n).representative hL x
    rw [← hv]
    exact hb y hy
  exact ⟨B, (norm_nonneg _).trans (he 0), he⟩

theorem periodic_after (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (i : Cube k) (a : Fin 3) (u : R3) :
    φ (grid h (after (n := side k) a i) + u) = φ (grid h i + h • axes a + u) := by
  rcases grid_after_cases h i a with he | ⟨hl, hr⟩
  · rw [he]
  · have he : grid h i + h • axes a + u =
        grid h (after (n := side k) a i) + u + L • axes a := by
      ext b
      by_cases hab : b = a
      · subst b
        simp only [PiLp.add_apply, PiLp.smul_apply, hl, hr, axes,
          EuclideanSpace.basisFun_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
        linarith
      · simp [after, hab, axes]
    rw [he, hp a]

theorem periodic_before (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (i : Cube k) (a : Fin 3) :
    φ (grid h (before (n := side k) a i)) = φ (grid h i - h • axes a) := by
  have he := periodic_after hp hw (before (n := side k) a i) a (-(h • axes a))
  have hi : after (n := side k) a (before a i) = i :=
    (translation (n := side k) a).apply_symm_apply i
  rw [hi, add_neg_cancel_right, ← sub_eq_add_neg] at he
  exact he.symm

theorem periodic_stencil (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (i : Cube k) :
    gridLap h φ i = ∑ a : Fin 3, (2 * φ (grid h i) - φ (grid h i + h • axes a) -
      φ (grid h i - h • axes a)) := by
  unfold gridLap
  rw [lap_centered]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have he := periodic_after hp hw i a 0
  rw [add_zero, add_zero] at he
  simp only [Function.comp_apply, he, periodic_before hp hw i a]

theorem periodic_stencilError (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (hh : 0 < h) (hφ : ContDiff ℝ 4 φ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M) (i : Cube k) :
    |stencilError h φ i| ≤ M * h ^ 4 / 4 := by
  rw [stencilError, periodic_stencil hp hw,
    laplacian_eq_iteratedFDeriv_orthonormalBasis φ axes, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, M * h ^ 4 / 12 := Finset.sum_le_sum fun a _ ↦
      centered_taylor_axis hφ hM hh (grid h i) (axes a) (axes.orthonormal.norm_eq_one a)
    _ = _ := by simp [nsmul_eq_mul]; ring

end SeedCore.V5.B8Delta
