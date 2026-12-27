import SeedCore.V5.Green.B8DeltaInfiniteGreen

/-!
Independent checks on the scale at one lattice spacing. The six edge
drops coincide by cubic symmetry, so the exact Poisson law determines
the nearest-neighbor interaction in every finite volume and in the limit.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem pointGreen_before_after (k : ℕ) (a : Fin 3) :
    pointGreen k (before (n := side k) a (center k)) =
      pointGreen k (after (n := side k) a (center k)) := by
  have he := congrFun (chargeGreen_mirror (m := k) (center k) a)
    (after (n := side k) a (center k))
  rw [Function.comp_apply, mirror_after_axis, mirror_fix _ _ _ rfl] at he
  exact he

theorem pointGreen_after_axes (k : ℕ) (a b : Fin 3) :
    pointGreen k (after (n := side k) a (center k)) =
      pointGreen k (after (n := side k) b (center k)) := by
  let σ := Equiv.swap a b
  have he := congrFun (pointGreen_reindex σ k) (after (n := side k) (σ a) (center k))
  rw [Function.comp_apply, reindexCube_after, show reindexCube k σ (center k) = center k from rfl,
    show σ a = b from Equiv.swap_apply_left a b] at he
  exact he

theorem finiteKernel_neighbor_drop (k : ℕ) (a : Fin 3) :
    finiteKernel k 0 - finiteKernel k (integerAxis a) = (1 - 1 / width k ^ 3) / 6 := by
  have hp := width_pos k
  have he := integerLap_finiteKernel (k := k) (m := 0)
    (by rw [integerPoint_zero, norm_zero]; positivity)
  have hc (b : Fin 3) :
      2 * finiteKernel k 0 - finiteKernel k (0 + integerAxis b) -
        finiteKernel k (0 - integerAxis b) =
      2 * (finiteKernel k 0 - finiteKernel k (integerAxis a)) := by
    unfold finiteKernel
    rw [integerNode_after, integerNode_before, integerNode_zero, pointGreen_before_after,
      pointGreen_after_axes k b a, ← zero_add (integerAxis a), integerNode_after, integerNode_zero]
    ring
  rw [integerLap, integerSource, ite_eq_left rfl] at he
  simp only [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat] at he
  unfold width
  linarith

theorem infiniteGreen_neighbor_drop (a : Fin 3) :
    infiniteGreen 0 - infiniteGreen (integerAxis a) = 1 / 6 := by
  have ht := (finiteKernel_tendsto 0).sub (finiteKernel_tendsto (integerAxis a))
  have hu := ((tendsto_const_nhds (x := (1 : ℝ))).sub (width_inverse_cube 1)).div_const 6
  rw [sub_zero] at hu
  exact tendsto_nhds_unique ht (hu.congr fun k ↦ (finiteKernel_neighbor_drop k a).symm)

theorem chargeGreen_diagonal_eq {k : ℕ} (p : Cube k) :
    chargeGreen (m := k) p p = finiteKernel k 0 := by
  have he := chargeGreen_translation (m := k) p p (center k - p)
  rw [sub_add_cancel] at he
  rw [finiteKernel, integerNode_zero]
  exact he.symm

theorem dipoleEnergy_eq {k : ℕ} (h Q : ℝ) (p q : Cube k) :
    dipoleEnergy (m := k) h Q p q =
      Q ^ 2 * (finiteKernel k 0 / h - scaledGreen h (displacement p q)) := by
  have he := dipole_interaction (m := k) h Q p q
  rw [selfEnergy, selfEnergy, chargeGreen_diagonal_eq p, chargeGreen_diagonal_eq q] at he
  rw [scaledGreen, pointGreen_displacement]
  unfold chargeGreen at he
  linarith

theorem dipoleEnergy_one_edge {k : ℕ} (h Q : ℝ) (p : Cube k) (a : Fin 3) :
    dipoleEnergy (m := k) h Q p (after (n := side k) a p) =
      Q ^ 2 * (1 - 1 / width k ^ 3) / (6 * h) := by
  have hd : displacement p (after (n := side k) a p) = integerNode k (integerAxis a) := by
    rw [displacement, shift_after (m := k), sub_add_cancel,
      ← zero_add (integerAxis a), integerNode_after, integerNode_zero]
  rw [dipoleEnergy_eq, hd, scaledGreen, ← sub_div,
    show pointGreen k (integerNode k (integerAxis a)) = finiteKernel k (integerAxis a) from rfl,
    finiteKernel_neighbor_drop]
  ring

end SeedCore.V5.B8Delta
