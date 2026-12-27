import SeedCore.V5.Green.B8DeltaIntegerGrid

/-!
The infinite-lattice positive Laplacian. Every finite periodic field
lifts to an exact solution on the integer lattice with the periodic
array of sources and the uniform background of the original finite cube.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

def integerLap (u : Z3 → ℝ) (m : Z3) :=
  ∑ a, (2 * u m - u (m + integerAxis a) - u (m - integerAxis a))

def finiteKernel (k : ℕ) (m : Z3) := pointGreen k (integerNode k m)

def integerSource (m : Z3) : ℝ := if m = 0 then 1 else 0

variable {k : ℕ} {m : Z3}

theorem integerLap_pullback (k : ℕ) (u : Cube k → ℝ) (m : Z3) :
    integerLap (u ∘ integerNode k) m = lap (n := side k) u (integerNode k m) := by
  simp only [integerLap, Function.comp_apply, integerNode_after, integerNode_before, lap_centered]

theorem integerLap_finiteKernel (hm : ‖integerPoint m‖ < ((k : ℝ) + 1) / 2) :
    integerLap (finiteKernel k) m = integerSource m - 1 / ((k : ℝ) + 1) ^ 3 := by
  have he : integerNode k m = center k ↔ m = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, integerNode_zero]⟩
    rw [← integerOffset_node hm, h, integerOffset_center]
  change integerLap (chargeGreen (m := k) (center k) ∘ integerNode k) m = _
  rw [integerLap_pullback, lap_chargeGreen, neutralPoint, siteCharge_eq]
  simp only [he]
  change integerSource m - 1 / (Fintype.card (Cube k) : ℝ) = _
  simp only [cube_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

theorem integerLap_sub (u v : Z3 → ℝ) (m : Z3) :
    integerLap (u - v) m = integerLap u m - integerLap v m := by
  simp only [integerLap, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem integerLap_congr {u v : Z3 → ℝ}
    (h : ∀ n : Z3, ‖integerPoint n‖ ≤ ‖integerPoint m‖ + 1 → u n = v n) :
    integerLap u m = integerLap v m := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h₁ : ‖integerPoint (m + integerAxis a)‖ ≤ ‖integerPoint m‖ + 1 := by
    rw [integerPoint_add_axis]
    exact (norm_add_le _ _).trans_eq (by rw [axes.orthonormal.norm_eq_one])
  have h₂ : ‖integerPoint (m - integerAxis a)‖ ≤ ‖integerPoint m‖ + 1 := by
    rw [integerPoint_sub_axis]
    exact (norm_sub_le _ _).trans_eq (by rw [axes.orthonormal.norm_eq_one])
  rw [h m (by linarith), h _ h₁, h _ h₂]

theorem integerLap_comp_point (f : R3 → ℝ) (m : Z3) :
    integerLap (f ∘ integerPoint) m = freeStencil 1 f (integerPoint m) := by
  simp only [integerLap, Function.comp_apply, integerPoint_add_axis, integerPoint_sub_axis,
    freeStencil, one_smul]

theorem integerLap_square (m : Z3) :
    integerLap (fun n ↦ ‖integerPoint n‖ ^ 2) m = -6 := by
  have he (a : Fin 3) : 2 * ‖integerPoint m‖ ^ 2 - ‖integerPoint (m + integerAxis a)‖ ^ 2 -
      ‖integerPoint (m - integerAxis a)‖ ^ 2 = -2 := by
    rw [integerPoint_add_axis, integerPoint_sub_axis]
    have h₁ := radialSquare_add (integerPoint m) a
    have h₂ := radialSquare_sub (integerPoint m) a
    unfold radialSquare at h₁ h₂
    linarith
  simp only [integerLap, he]
  norm_num

theorem integerLap_abs_le (u : Z3 → ℝ) (m : Z3) :
    integerLap (fun n ↦ |u n|) m ≤ |integerLap u m| := by
  refine le_trans ?_ (polarity_le (u m) (integerLap u m))
  rw [integerLap, integerLap, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  linarith [polarity_self (u m), polarity_le (u m) (u (m + integerAxis a)),
    polarity_le (u m) (u (m - integerAxis a))]

end SeedCore.V5.B8Delta
