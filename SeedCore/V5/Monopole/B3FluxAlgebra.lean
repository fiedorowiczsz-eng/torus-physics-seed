import SeedCore.V5.Monopole.B3FluxBase

/-! # Algebra iloczynu mieszanego i tożsamość 't Hoofta ze znakiem SEED -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

theorem det3_coords (a b c : Space) :
    det3 a b c =
      a 0 * (b 1 * c 2 - b 2 * c 1) +
      a 1 * (b 2 * c 0 - b 0 * c 2) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp [det3, adjCross, PiLp.inner_apply, Fin.sum_univ_three]

theorem inner_cross_self (a b : Space) : ⟪b, adjCross a b⟫ = 0 := by
  simp [adjCross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem adjCross_smul_right (a b : Space) (r : ℝ) :
    adjCross a (r • b) = r • adjCross a b := by
  ext i
  fin_cases i <;> simp [adjCross] <;> ring

theorem norm_adjCross_le (a b : Space) : ‖adjCross a b‖ ≤ ‖a‖ * ‖b‖ := by
  have he : ‖adjCross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
    simp [space_norm_sq, adjCross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [he, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem det3_energy_bound {n : Space} (hn : ‖n‖ = 1) (u v : Space) :
    |det3 n u v| ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  have h := abs_real_inner_le_norm (adjCross u v) n
  rw [hn, mul_one] at h
  exact (h.trans (norm_adjCross_le u v)).trans (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])

private theorem det3_sub_both (n u v a b : Space) :
    det3 n (u - a) (v - b) = det3 n u v - det3 n u b - det3 n a v + det3 n a b := by
  simp [det3_coords]
  ring

private theorem det3_cross_right (n u b : Space) :
    det3 n u (adjCross b n) = ⟪n, b⟫ * ⟪n, u⟫ - ‖n‖ ^ 2 * ⟪u, b⟫ := by
  simp [det3_coords, space_norm_sq, adjCross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem det3_cross_left (n a v : Space) :
    det3 n (adjCross a n) v = ‖n‖ ^ 2 * ⟪a, v⟫ - ⟪n, a⟫ * ⟪n, v⟫ := by
  simp [det3_coords, space_norm_sq, adjCross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem det3_cross_both (n a b : Space) :
    det3 n (adjCross a n) (adjCross b n) = ‖n‖ ^ 2 * ⟪adjCross a b, n⟫ := by
  rw [det3_cross_right, inner_cross_self, mul_zero, zero_sub]
  have hi : ⟪adjCross a n, b⟫ = -⟪adjCross a b, n⟫ := by
    simp [adjCross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [hi, mul_neg, neg_neg]

/-- D = d − A × w dopuszczonej przez rdzeń konwencji generatorów.
W wyrażeniu po prawej pierwszy nawias to rotacja potencjału ⟪A,n⟫.
Argumenty u,v są odpowiednimi pochodnymi kierunku, a da,db pochodnymi koneksji. -/
theorem tHooft_algebra {n u v : Space} (hn : ‖n‖ = 1) (hu : ⟪n, u⟫ = 0)
    (hv : ⟪n, v⟫ = 0) (a b da db : Space) :
    ⟪da - db - adjCross a b, n⟫ =
      (⟪b, u⟫ + ⟪da, n⟫ - (⟪a, v⟫ + ⟪db, n⟫)) +
        det3 n u v - det3 n (u - adjCross a n) (v - adjCross b n) := by
  rw [det3_sub_both, det3_cross_both, det3_cross_right, det3_cross_left, hu, hv, hn,
    inner_sub_left, inner_sub_left, real_inner_comm u b]
  ring

theorem axis_expansion (x : Space) :
    x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
  ext i
  fin_cases i <;> simp [axis, EuclideanSpace.single]

set_option maxHeartbeats 800000 in
private theorem det3_linear_arguments (n a b c u v : Space) :
    det3 n (u 0 • a + u 1 • b + u 2 • c) (v 0 • a + v 1 • b + v 2 • c) =
      adjCross u v 0 * det3 n b c + adjCross u v 1 * det3 n c a +
        adjCross u v 2 * det3 n a b := by
  simp [det3_coords, adjCross]
  ring

/-- Dwuliniowa forma po zastosowaniu odwzorowania liniowego w obu argumentach. -/
theorem det3_pullback (L : Space →L[ℝ] Space) (n u v : Space) :
    det3 n (L u) (L v) =
      ∑ i : Fin 3, adjCross u v i *
        det3 n (L (axis (cyclicNext i))) (L (axis (cyclicPrev i))) := by
  have he (x : Space) : L x = x 0 • L (axis 0) + x 1 • L (axis 1) + x 2 • L (axis 2) := by
    conv_lhs => rw [axis_expansion x]
    simp only [map_add, map_smul]
  rw [he u, he v, det3_linear_arguments, Fin.sum_univ_three]
  rfl

end SeedCore.V5.B3Flux
