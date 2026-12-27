import SeedCore.V5.Green.B8DeltaIntegerReflection
import SeedCore.V5.Green.B8DeltaIntegerSlope

/-!
Coordinate monotonicity of the decaying Green function on the integer
lattice. On one side of the bisector of an edge, take the negative part
of the signed edge drop. Reflection controls neighbors across the cut.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B8Delta

def axisDrop (a : Fin 3) (m : Z3) := infiniteGreen m - infiniteGreen (m + integerAxis a)

def negativeDrop (a : Fin 3) (m : Z3) :=
  if 0 ≤ m a then min (axisDrop a m) 0 else 0

variable {a : Fin 3} {m : Z3}

theorem axisDrop_decay (a : Fin 3) : vanishesOnLattice (axisDrop a) := by
  have he : vanishesOnLattice (fun m ↦ infiniteGreen (m + integerAxis a)) := by
    intro ε hε
    obtain ⟨R, hR⟩ := infiniteGreen_decay ε hε
    refine ⟨R + 1, fun m hm ↦ hR _ ?_⟩
    rw [integerPoint_add_axis]
    have hu := norm_sub_le (integerPoint m + axes a) (axes a)
    rw [add_sub_cancel_right, axes.orthonormal.norm_eq_one] at hu
    linarith
  exact infiniteGreen_decay.sub he

theorem axisDrop_lap_nonneg (hm : 0 ≤ m a) : 0 ≤ integerLap (axisDrop a) m := by
  have he : axisDrop a = infiniteGreen - (fun n ↦ infiniteGreen (integerAxis a + n)) := by
    funext n
    rw [axisDrop, Pi.sub_apply, add_comm n]
  have hn : integerAxis a + m ≠ 0 := by
    intro h
    have hu := congrFun h a
    simp [integerAxis] at hu
    omega
  rw [he, integerLap_sub, integerLap_translate, infiniteGreen_lap, infiniteGreen_lap,
    integerSource, integerSource, ite_eq_right hn, sub_zero]
  split <;> norm_num

theorem axisDrop_reflect (hm : m a = 0) :
    axisDrop a (m - integerAxis a) = -axisDrop a m := by
  have he : integerFlip a m = m := by
    unfold integerFlip
    rw [show -(m a) = m a by rw [hm, neg_zero], Function.update_eq_self]
  have hu := infiniteGreen_even a (m + integerAxis a)
  rw [integerFlip_add, he, integerFlip_axis, ← sub_eq_add_neg] at hu
  rw [axisDrop, sub_add_cancel, hu, axisDrop]
  ring

theorem negativeDrop_nonpos (a : Fin 3) (m : Z3) : negativeDrop a m ≤ 0 := by
  rw [negativeDrop]
  split
  · exact min_le_right _ _
  · exact le_rfl

theorem negativeDrop_le (hm : 0 ≤ m a) : negativeDrop a m ≤ axisDrop a m := by
  rw [negativeDrop, ite_eq_left hm]
  exact min_le_left _ _

theorem negativeDrop_decay (a : Fin 3) : vanishesOnLattice (negativeDrop a) := by
  intro ε hε
  obtain ⟨R, hR⟩ := axisDrop_decay a ε hε
  refine ⟨R, fun m hm ↦ ?_⟩
  rw [abs_le]
  refine ⟨?_, (negativeDrop_nonpos a m).trans hε.le⟩
  rw [negativeDrop]
  split
  · exact le_min (abs_le.mp (hR m hm)).1 (by linarith)
  · linarith

theorem negativeDrop_lap_nonneg (a : Fin 3) (m : Z3) :
    0 ≤ integerLap (negativeDrop a) m := by
  by_cases hz : negativeDrop a m = 0
  · refine Finset.sum_nonneg fun b _ ↦ ?_
    rw [hz]
    linarith [negativeDrop_nonpos a (m + integerAxis b), negativeDrop_nonpos a (m - integerAxis b)]
  have hm : 0 ≤ m a := by
    by_contra h
    exact hz (ite_eq_right h)
  have hn : axisDrop a m < 0 := by
    by_contra! h
    exact hz (by rw [negativeDrop, ite_eq_left hm, min_eq_right h])
  have he : negativeDrop a m = axisDrop a m := by rw [negativeDrop, ite_eq_left hm, min_eq_left hn.le]
  refine (axisDrop_lap_nonneg hm).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  have hp : 0 ≤ (m + integerAxis b) a := by
    simp only [Pi.add_apply, integerAxis]
    split <;> omega
  have hq : negativeDrop a (m - integerAxis b) ≤ axisDrop a (m - integerAxis b) := by
    by_cases h : 0 ≤ (m - integerAxis b) a
    · exact negativeDrop_le h
    simp only [Pi.sub_apply, integerAxis] at h
    by_cases hab : a = b
    · subst b
      rw [axisDrop_reflect (by simp only [ite_true] at h; omega : m a = 0)]
      exact (negativeDrop_nonpos a _).trans (neg_nonneg.mpr hn.le)
    · rw [ite_eq_right hab] at h
      omega
  rw [he]
  linarith [negativeDrop_le hp]

theorem infiniteGreen_step_le (hm : 0 ≤ m a) :
    infiniteGreen (m + integerAxis a) ≤ infiniteGreen m := by
  have h := integerLap_nonnegative (negativeDrop_decay a) (negativeDrop_lap_nonneg a) m
  exact sub_nonneg.mp (h.trans (negativeDrop_le hm))

end SeedCore.V5.B8Delta
