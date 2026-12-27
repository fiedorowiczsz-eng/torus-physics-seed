import SeedCore.V5.Green.B8DeltaNodeCoulomb

/-!
The infinite cubic lattice and its quotient maps. Integer coordinates
are reduced using the additive group of each finite axis. At distance
strictly below half the period the representatives agree exactly.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

abbrev Z3 := Fin 3 → ℤ

def integerPoint (m : Z3) : R3 := WithLp.toLp 2 fun a ↦ (m a : ℝ)

def integerAxis (a : Fin 3) : Z3 := fun b ↦ if b = a then 1 else 0

def integerNode (k : ℕ) (m : Z3) : Cube k :=
  fun a ↦ (m a + (↑(k / 2) : ℤ)) • (1 : Fin (k + 1))

def integerOffset {k : ℕ} (p : Cube k) : Z3 :=
  fun a ↦ ((p a).val : ℤ) - ↑(k / 2)

variable {k : ℕ} {m : Z3}

@[simp] theorem integerPoint_apply (m : Z3) (a : Fin 3) :
    integerPoint m a = (m a : ℝ) := rfl

@[simp] theorem integerPoint_zero : integerPoint 0 = 0 := by ext a; simp

theorem integerPoint_injective : Function.Injective integerPoint := by
  intro u v he
  funext a
  exact_mod_cast (show (u a : ℝ) = v a from congrArg (fun z : R3 ↦ z a) he)

@[simp] theorem integerPoint_add_axis (m : Z3) (a : Fin 3) :
    integerPoint (m + integerAxis a) = integerPoint m + axes a := by
  ext b
  by_cases hb : b = a <;> simp [integerAxis, hb, axes]

@[simp] theorem integerPoint_sub_axis (m : Z3) (a : Fin 3) :
    integerPoint (m - integerAxis a) = integerPoint m - axes a := by
  ext b
  by_cases hb : b = a <;> simp [integerAxis, hb, axes]

theorem integerNode_after (k : ℕ) (m : Z3) (a : Fin 3) :
    integerNode k (m + integerAxis a) = after (n := side k) a (integerNode k m) := by
  funext b
  by_cases hb : b = a
  · subst b
    simp [integerNode, after, integerAxis, add_zsmul, add_right_comm]
  · simp [integerNode, after, integerAxis, hb]

theorem integerNode_before (k : ℕ) (m : Z3) (a : Fin 3) :
    integerNode k (m - integerAxis a) = before (n := side k) a (integerNode k m) := by
  have he := integerNode_after k (m - integerAxis a) a
  rw [sub_add_cancel] at he
  rw [he, before_after_node]

open Fin.NatCast in
theorem integerAxis_cast (i : Fin (k + 1)) :
    ((i.val : ℤ) • (1 : Fin (k + 1))) = i := by
  have he (n : ℕ) : n • (1 : Fin (k + 1)) = (n : Fin (k + 1)) := by
    induction n with
    | zero => rw [zero_smul, Nat.cast_zero]
    | succ n ih => rw [succ_nsmul, ih, Nat.cast_succ]
  rw [natCast_zsmul, he]
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

@[simp] theorem integerNode_offset (p : Cube k) : integerNode k (integerOffset p) = p := by
  funext a
  rw [integerNode, integerOffset, sub_add_cancel]
  exact integerAxis_cast _

@[simp] theorem integerPoint_offset (p : Cube k) : integerPoint (integerOffset p) = grid 1 p := by
  ext a
  simp only [integerPoint_apply, integerOffset, Int.cast_sub, Int.cast_natCast, grid_apply, one_mul]

@[simp] theorem integerOffset_center (k : ℕ) : integerOffset (center k) = 0 := by
  funext a
  simp [integerOffset, center]

@[simp] theorem integerNode_zero (k : ℕ) : integerNode k 0 = center k := by
  simpa only [integerOffset_center] using integerNode_offset (center k)

theorem integerOffset_node (hm : ‖integerPoint m‖ < ((k : ℝ) + 1) / 2) :
    integerOffset (integerNode k m) = m := by
  funext a
  have he := (PiLp.norm_apply_le (integerPoint m) a).trans_lt hm
  rw [Real.norm_eq_abs, integerPoint_apply, abs_lt] at he
  have hl : -((k : ℤ) + 1) < 2 * m a := by
    exact_mod_cast (show -((k : ℝ) + 1) < 2 * (m a : ℝ) by linarith)
  have hr : 2 * m a < (k : ℤ) + 1 := by
    exact_mod_cast (show 2 * (m a : ℝ) < k + 1 by linarith)
  let i : Fin (k + 1) := ⟨(m a + (↑(k / 2) : ℤ)).toNat, by omega⟩
  have hi : (i.val : ℤ) = m a + ↑(k / 2) := by dsimp [i]; omega
  have hu : integerNode k m a = i := by rw [integerNode, ← hi, integerAxis_cast]
  rw [integerOffset, hu, hi, add_sub_cancel_right]

theorem grid_integerNode (hm : ‖integerPoint m‖ < ((k : ℝ) + 1) / 2) :
    grid 1 (integerNode k m) = integerPoint m := by
  rw [← integerPoint_offset, integerOffset_node hm]

end SeedCore.V5.B8Delta
