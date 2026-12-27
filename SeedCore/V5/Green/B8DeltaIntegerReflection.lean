import SeedCore.V5.Green.B8DeltaInfinitePositive

/-!
Coordinate reflections for the finite quotient and for its limit at
fixed mesh. In the definition of the quotient the center offset is
retained, including for even periods.
-/

set_option autoImplicit false

noncomputable section

open Filter

namespace SeedCore.V5.B8Delta

def integerFlip (a : Fin 3) (m : Z3) : Z3 := Function.update m a (-(m a))

def integerEven (f : Z3 → ℝ) : Prop := ∀ a m, f (integerFlip a m) = f m

theorem integerNode_flip (k : ℕ) (a : Fin 3) (m : Z3) :
    integerNode k (integerFlip a m) = mirror (m := k) (center k) a (integerNode k m) := by
  funext b
  by_cases hb : b = a
  · subst b
    rw [mirror, Function.update_self, ← integerNode_zero k, integerNode, integerFlip,
      Function.update_self, integerNode, integerNode, Pi.zero_apply, zero_add,
      add_zsmul, neg_zsmul, add_zsmul]
    abel
  · simp only [mirror, integerNode, integerFlip, Function.update_of_ne hb]

theorem finiteKernel_even (k : ℕ) : integerEven (finiteKernel k) := by
  intro a m
  rw [finiteKernel, integerNode_flip]
  exact congrFun (chargeGreen_mirror (m := k) (center k) a) (integerNode k m)

theorem infiniteGreen_even : integerEven infiniteGreen := by
  intro a m
  exact tendsto_nhds_unique (finiteKernel_tendsto (integerFlip a m))
    ((finiteKernel_tendsto m).congr fun k ↦ (finiteKernel_even k a m).symm)

theorem integerPoint_flip (a : Fin 3) (m : Z3) :
    integerPoint (integerFlip a m) = flipPoint a (integerPoint m) := by
  ext b
  by_cases hb : b = a <;> simp [integerFlip, flipPoint, hb]

theorem integerFlip_axis (a : Fin 3) : integerFlip a (integerAxis a) = -integerAxis a := by
  funext b
  by_cases hb : b = a <;> simp [integerFlip, integerAxis, hb]

theorem integerFlip_add (a : Fin 3) (m n : Z3) :
    integerFlip a (m + n) = integerFlip a m + integerFlip a n := by
  funext b
  by_cases hb : b = a <;> simp [integerFlip, hb]
  abel

theorem integerFlip_sub (a : Fin 3) (m n : Z3) :
    integerFlip a (m - n) = integerFlip a m - integerFlip a n := by
  funext b
  by_cases hb : b = a <;> simp [integerFlip, hb]
  abel

theorem integerFlip_other {a b : Fin 3} (hab : a ≠ b) :
    integerFlip a (integerAxis b) = integerAxis b := by
  have he : -(integerAxis b a) = integerAxis b a := by simp [integerAxis, hab]
  rw [integerFlip, he, Function.update_eq_self]

end SeedCore.V5.B8Delta
