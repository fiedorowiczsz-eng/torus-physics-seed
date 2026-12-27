import SeedCore.V5.Green.B8DeltaBarrierAlgebra
import SeedCore.V5.Green.B8DeltaStencil

/-!
A compact nonnegative lattice barrier. Its positive Laplacian dominates
a point charge minus a bounded density on a box of radius R+1. The proof
uses only the actual nearest-neighbour stencil, including periodic wrapping.
-/

set_option autoImplicit false

noncomputable section

open Real InnerProductSpace

namespace SeedCore.V5.B8Delta

def radialSquare (x : R3) := ‖x‖ ^ 2 + 1024

theorem radialSquare_large (x : R3) : 1024 ≤ radialSquare x :=
  le_add_of_nonneg_left (sq_nonneg _)

theorem radialSquare_pos (x : R3) : 0 < radialSquare x := by unfold radialSquare; positivity

theorem radialSquare_axis (x : R3) (a : Fin 3) : (x a) ^ 2 ≤ radialSquare x := by
  have he := PiLp.norm_apply_le x a
  rw [Real.norm_eq_abs] at he
  have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hu
  exact hu.trans (le_add_of_nonneg_right (by norm_num))

theorem radialSquare_add (x : R3) (a : Fin 3) :
    radialSquare (x + axes a) = radialSquare x + (1 + 2 * x a) := by
  rw [radialSquare, radialSquare, norm_add_sq_real, axes.orthonormal.norm_eq_one,
    EuclideanSpace.inner_basisFun_real]
  ring

theorem radialSquare_sub (x : R3) (a : Fin 3) :
    radialSquare (x - axes a) = radialSquare x + (1 + 2 * (-x a)) := by
  rw [radialSquare, radialSquare, norm_sub_sq_real, axes.orthonormal.norm_eq_one,
    EuclideanSpace.inner_basisFun_real]
  ring

def barrier (R : ℝ) (x : R3) : ℝ := shellWeight R (radialSquare x)

variable {R : ℝ} {x : R3}

theorem barrier_support (hR : 0 < R) (x : R3) (hx : R ≤ ‖x‖) : barrier R x = 0 := by
  have he : ¬ radialSquare x ≤ R ^ 2 := by
    unfold radialSquare
    linarith [pow_le_pow_left₀ hR.le hx 2]
  exact ite_eq_right he

def barrierDiff (R : ℝ) (x : R3) (a : Fin 3) : ℝ :=
  2 * barrier R x - barrier R (x + axes a) - barrier R (x - axes a)

theorem barrierDiff_inner (hR : 0 < R) (hx : radialSquare x ≤ R ^ 2) (a : Fin 3) :
    (1 / √(radialSquare x)) *
      (1 / radialSquare x - (3 * (x a) ^ 2 + 801) / radialSquare x ^ 2) -
      1 / R ^ 3 ≤ barrierDiff R x a := by
  have hp := inverseRoot_pair (radialSquare_large x) (radialSquare_axis x a)
  rw [← radialSquare_add, ← radialSquare_sub] at hp
  have hu := shellWeight_le hR (radialSquare_pos (x + axes a))
  have hv := shellWeight_le hR (radialSquare_pos (x - axes a))
  rw [barrierDiff, barrier, barrier, barrier, show shellWeight R (radialSquare x) =
    1 / √(radialSquare x) - 3 / (2 * R) + radialSquare x / (2 * R ^ 3) from ite_eq_left hx]
  have he : radialSquare (x + axes a) / (2 * R ^ 3) +
      radialSquare (x - axes a) / (2 * R ^ 3) =
      2 * (radialSquare x / (2 * R ^ 3)) + 1 / R ^ 3 := by
    rw [radialSquare_add, radialSquare_sub]
    ring
  linarith

theorem barrier_inner (hR : 0 < R) (hx : radialSquare x ≤ R ^ 2) :
    (1 / √(radialSquare x)) * (669 / radialSquare x ^ 2) - 3 / R ^ 3 ≤
      ∑ a, barrierDiff R x a := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ ↦ barrierDiff_inner hR hx a)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hs := radialSquare_pos x
  field_simp
  unfold radialSquare
  ring

theorem barrier_exterior_neighbor (hR : 2 ≤ R) (hx : R ^ 2 < radialSquare x)
    {y : R3} (hy : ‖x‖ ≤ ‖y‖ + 1) : barrier R y ≤ 3 / R ^ 3 := by
  apply shellWeight_boundary hR (radialSquare_pos _)
  have he : ‖y‖ ≤ √(radialSquare y) :=
    le_sqrt_of_sq_le (le_add_of_nonneg_right (by norm_num))
  have hsq := sq_sqrt (radialSquare_pos y).le
  have hxy := pow_le_pow_left₀ (norm_nonneg x) hy 2
  have hh : R ^ 2 ≤ (√(radialSquare y) + 1) ^ 2 := by
    unfold radialSquare at *
    nlinarith
  nlinarith [sqrt_nonneg (radialSquare y)]

theorem barrier_exterior (hR : 2 ≤ R) (hx : R ^ 2 < radialSquare x) :
    -(18 / R ^ 3) ≤ ∑ a, barrierDiff R x a := by
  calc
    _ = ∑ _a : Fin 3, -(6 / R ^ 3) := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have h₁ := norm_sub_le (x + axes a) (axes a)
      have h₂ := norm_add_le (x - axes a) (axes a)
      rw [add_sub_cancel_right, axes.orthonormal.norm_eq_one] at h₁
      rw [sub_add_cancel, axes.orthonormal.norm_eq_one] at h₂
      rw [barrierDiff, show barrier R x = 0 from ite_eq_right hx.not_ge]
      linear_combination barrier_exterior_neighbor hR hx h₁ + barrier_exterior_neighbor hR hx h₂

/-- A fixed strictly positive lower bound at the singular lattice site. -/
def barrierCharge : ℝ := 669 / (32 * 1024 ^ 2)

theorem barrierCharge_pos : 0 < barrierCharge := by unfold barrierCharge; norm_num

theorem barrier_point_bound (hR : 32 ≤ R) (x : R3) :
    (if x = 0 then barrierCharge else 0) ≤
      (∑ a, barrierDiff R x a) + 18 / R ^ 3 := by
  have hr : 0 < R := by linarith
  by_cases hx : radialSquare x ≤ R ^ 2
  · have he := barrier_inner hr hx
    have hdiv : 0 ≤ 1 / R ^ 3 := by positivity
    by_cases hz : x = 0
    · subst x
      rw [ite_eq_left rfl]
      have h₀ : radialSquare 0 = 1024 := by norm_num [radialSquare]
      have h₁ : √(radialSquare 0) = 32 := by
        rw [h₀, show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h₁, h₀] at he
      unfold barrierCharge
      linear_combination he + 15 * hdiv
    · rw [ite_eq_right hz]
      have hs := radialSquare_pos x
      have hpos : 0 ≤ (1 / √(radialSquare x)) * (669 / radialSquare x ^ 2) := by positivity
      linear_combination he + hpos + 15 * hdiv
  · have hn : x ≠ 0 := by
      intro hz
      subst x
      norm_num [radialSquare] at hx
      nlinarith
    rw [ite_eq_right hn]
    linarith [barrier_exterior (by linarith : 2 ≤ R) (not_le.mp hx)]

theorem barrier_stencil (hR : 32 ≤ R) {k : ℕ} (hk : R ≤ (↑(k / 2) : ℝ)) (i : Cube k) :
    (if i = center k then barrierCharge else 0) ≤ gridLap 1 (barrier R) i +
      (if ‖grid 1 i‖ < R + 1 then 18 / R ^ 3 else 0) := by
  have hr : 0 < R := by linarith
  rw [gridLap_formula one_pos (by simpa using hk : R ≤ (↑(k / 2) : ℝ) * 1) (barrier_support hr)]
  simp only [one_smul]
  by_cases hi : ‖grid 1 i‖ < R + 1
  · rw [ite_eq_left hi]
    refine le_trans ?_ (barrier_point_bound hR (grid 1 i))
    split
    next he => rw [he, grid_center, ite_eq_left rfl]
    next => split <;> first | exact barrierCharge_pos.le | exact le_rfl
  · have hn : i ≠ center k := by
      intro he
      rw [he, grid_center, norm_zero] at hi
      linarith
    rw [ite_eq_right hi, ite_eq_right hn, add_zero]
    apply Finset.sum_nonneg
    intro a _
    have h₁ := norm_sub_le (grid 1 i + axes a) (axes a)
    have h₂ := norm_add_le (grid 1 i - axes a) (axes a)
    rw [add_sub_cancel_right, axes.orthonormal.norm_eq_one] at h₁
    rw [sub_add_cancel, axes.orthonormal.norm_eq_one] at h₂
    rw [barrier_support hr (grid 1 i) (by linarith),
      barrier_support hr (grid 1 i + axes a) (by linarith),
      barrier_support hr (grid 1 i - axes a) (by linarith)]
    norm_num

end SeedCore.V5.B8Delta
