import SeedCore.V5.Green.B8DeltaInfiniteUnique
import SeedCore.V5.Green.B8DeltaInfiniteVolume
import SeedCore.V5.Green.B8DeltaNeighbor

/-!
The infinite Green function is strictly positive. A zero would force
all six neighbors to vanish, hence the value at the source as well.
-/

set_option autoImplicit false

noncomputable section

open Filter

namespace SeedCore.V5.B8Delta

theorem infiniteGreen_zero_neighbors {m : Z3} (h : infiniteGreen m = 0) (a : Fin 3) :
    infiniteGreen (m + integerAxis a) = 0 ∧ infiniteGreen (m - integerAxis a) = 0 := by
  let f := fun b ↦ infiniteGreen (m + integerAxis b) + infiniteGreen (m - integerAxis b)
  have he : integerLap infiniteGreen m = -(∑ b, f b) := by
    rw [integerLap, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by unfold f; rw [h]; ring
  have hn := infiniteGreen_lap m
  have hp : 0 ≤ integerSource m := by unfold integerSource; split <;> norm_num
  have hu : f a ≤ ∑ b, f b := Finset.single_le_sum (f := f)
    (fun _ _ ↦ add_nonneg (infiniteGreen_nonneg _) (infiniteGreen_nonneg _)) (Finset.mem_univ _)
  have hb : f a ≤ 0 := by linarith
  exact (add_eq_zero_iff_of_nonneg (infiniteGreen_nonneg _) (infiniteGreen_nonneg _)).mp
    (le_antisymm hb (add_nonneg (infiniteGreen_nonneg _) (infiniteGreen_nonneg _)))

theorem infiniteGreen_zero_line {m : Z3} (h : infiniteGreen m = 0) (a : Fin 3) (z : ℤ) :
    infiniteGreen (m + z • integerAxis a) = 0 := by
  induction z using Int.induction_on with
  | zero => simpa only [zero_smul, add_zero] using h
  | succ n ih =>
    rw [add_smul, one_smul, ← add_assoc]
    exact (infiniteGreen_zero_neighbors ih a).1
  | pred n ih =>
    rw [sub_smul, one_smul, ← add_sub_assoc]
    exact (infiniteGreen_zero_neighbors ih a).2

theorem infiniteGreen_pos (m : Z3) : 0 < infiniteGreen m := by
  by_contra! h
  have hz := le_antisymm h (infiniteGreen_nonneg m)
  have h₀ := infiniteGreen_zero_line hz 0 (-(m 0))
  have h₁ := infiniteGreen_zero_line h₀ 1 (-(m 1))
  have h₂ := infiniteGreen_zero_line h₁ 2 (-(m 2))
  have he : m + -(m 0) • integerAxis 0 + -(m 1) • integerAxis 1 + -(m 2) • integerAxis 2 = 0 := by
    funext a
    fin_cases a <;> simp [integerAxis]
  rw [he] at h₂
  linarith [infiniteGreen_diagonal_pos]

theorem infiniteGreen_source_range : 1 / 6 < infiniteGreen 0 ∧ infiniteGreen 0 ≤ 6 := by
  constructor
  · linarith [infiniteGreen_pos (integerAxis 0), infiniteGreen_neighbor_drop 0]
  · refine le_of_tendsto' (finiteKernel_tendsto 0) ?_
    exact fun k ↦ (le_abs_self _).trans (pointGreen_bound k _)

end SeedCore.V5.B8Delta
