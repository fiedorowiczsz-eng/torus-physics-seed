import SeedCore.V5.Monopole.B3IntBase
import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Siatka prostokątna

Dowolne pokrycie otwarte wystarcza do otrzymania wspólnej siatki.
Podział całki i teleskopowanie brzegów są niezależne od geometrii sfery.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

open Set MeasureTheory

def cell (a b c d : ℝ) : Set Plane := uIcc a b ×ˢ uIcc c d

theorem rectangle_mesh {ι : Type*} {U : ι → Set Plane} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (ho : ∀ i, IsOpen (U i))
    (hcover : Icc a b ×ˢ Icc c d ⊆ ⋃ i, U i) :
    ∃ (X Y : ℕ → ℝ) (M N : ℕ), X 0 = a ∧ X M = b ∧ Y 0 = c ∧ Y N = d ∧
      ∀ i j, ∃ k, cell (X i) (X (i + 1)) (Y j) (Y (j + 1)) ⊆ U k := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.prod isCompact_Icc) ho hcover
  have ht := half_pos hδ
  let X := Icc.addNSMul hab (δ / 2)
  let Y := Icc.addNSMul hcd (δ / 2)
  obtain ⟨M, hM⟩ := Icc.addNSMul_eq_right hab ht
  obtain ⟨N, hN⟩ := Icc.addNSMul_eq_right hcd ht
  refine ⟨fun i => (X i : ℝ), fun j => (Y j : ℝ), M, N,
    Icc.addNSMul_zero hab, hM M le_rfl, Icc.addNSMul_zero hcd, hN N le_rfl, ?_⟩
  intro i j
  obtain ⟨k, hk⟩ := hball ((X i : ℝ), (Y j : ℝ)) ⟨(X i).property, (Y j).property⟩
  refine ⟨k, fun p hp => hk ?_⟩
  have hx : (X i : ℝ) ≤ X (i + 1) := Icc.monotone_addNSMul hab ht.le (Nat.le_succ i)
  have hy : (Y j : ℝ) ≤ Y (j + 1) := Icc.monotone_addNSMul hcd ht.le (Nat.le_succ j)
  rw [cell, uIcc_of_le hx, uIcc_of_le hy] at hp
  have hpx : p.1 ∈ Icc a b :=
    ⟨(X i).property.1.trans hp.1.1, hp.1.2.trans (X (i + 1)).property.2⟩
  have hpy : p.2 ∈ Icc c d :=
    ⟨(Y j).property.1.trans hp.2.1, hp.2.2.trans (Y (j + 1)).property.2⟩
  apply Metric.mem_ball.mpr
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (max_le
    (Icc.abs_sub_addNSMul_le hab ht.le (t := ⟨p.1, hpx⟩) i hp.1)
    (Icc.abs_sub_addNSMul_le hcd ht.le (t := ⟨p.2, hpy⟩) j hp.2)).trans_lt (half_lt_self hδ)

/-- Rozkład rzeczywistej całki iterowanej na sumę po komórkach. -/
theorem area_grid {n : Plane → Space} (h : Continuous (density n))
    (X Y : ℕ → ℝ) (M N : ℕ) :
    area n (X 0) (X M) (Y 0) (Y N) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        area n (X i) (X (i + 1)) (Y j) (Y (j + 1)) := by
  have hp (c d : ℝ) : Continuous (fun x => ∫ y in c..d, density n (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => density n (x, y)) h c d
  unfold area
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := X) (n := M)
    (fun _ _ => (hp (Y 0) (Y N)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_finsetSum
    (f := fun j x => ∫ y in Y j..Y (j + 1), density n (x, y))
    (fun j _ => (hp (Y j) (Y (j + 1))).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hx : Continuous (fun y => density n (x, y)) :=
    h.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.sum_integral_adjacent_intervals
    (a := Y) (n := N) (fun _ _ => hx.intervalIntegrable _ _)).symm

/-- Kasowanie wspólnych boków i obu par utożsamionych brzegów.
Obejmuje też przypadek, w którym jedna para brzegów jest stała. -/
theorem grid_cancel {G : Type*} [AddCommGroup G] (H V : ℕ → ℕ → G) (M N : ℕ)
    (hh : ∀ i, H i 0 = H i N) (hv : ∀ j, V 0 j = V M j) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
      (H i j - H i (j + 1) + (V (i + 1) j - V i j))) = 0 := by
  have row (i : ℕ) :
      (∑ j ∈ Finset.range N, (H i j - H i (j + 1) + (V (i + 1) j - V i j))) =
        (∑ j ∈ Finset.range N, V (i + 1) j) - ∑ j ∈ Finset.range N, V i j := by
    rw [Finset.sum_add_distrib, Finset.sum_range_sub', hh, sub_self, zero_add,
      Finset.sum_sub_distrib]
  simp_rw [row]
  rw [Finset.sum_range_sub (fun i => ∑ j ∈ Finset.range N, V i j) M]
  simp_rw [hv, sub_self]

end SeedCore.V5.B3Int
