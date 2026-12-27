import Mathlib.Data.ZMod.Defs
import SeedCore.V5.Zeeman.B7WilsonBase

/-!
# B7.2. Naprzemienne składowe strumienia

Znaki wzdłuż osi mają okres dwa. Na torusie są charakterami przesunięć
tylko przy parzystej długości tej osi. Interesuje nas iloczyn dwóch
takich znaków i odpowiadający mu współczynnik strumienia przez płytkę.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology Fin.CommRing

variable {n : Fin 3 → ℕ}

def alternating (a : Fin 3) (x : Sites n) : ℝ := (-1 : ℝ) ^ (x a).val

def checker (a b : Fin 3) (x : Sites n) : ℝ := alternating a x * alternating b x

theorem alternating_sq (a : Fin 3) (x : Sites n) : alternating a x ^ 2 = 1 := by
  rw [alternating, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem checker_sq (a b : Fin 3) (x : Sites n) : checker a b x ^ 2 = 1 := by
  rw [checker, mul_pow, alternating_sq, alternating_sq, mul_one]

variable [∀ a, NeZero (n a)]

private theorem cyclic_flip {k : ℕ} [NeZero k] (h : Even k) (i : Fin k) :
    (-1 : ℝ) ^ (i + 1).val = -((-1 : ℝ) ^ i.val) := by
  have he : ((i.val + 1 : ℕ) : Fin k) = i + 1 := by
    rw [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
  have hv : (i + 1).val = (i.val + 1) % k := by
    rw [← he, Fin.val_natCast]
  rw [hv]
  by_cases hk : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hk, pow_succ, mul_neg_one]
  have hk' : i.val + 1 = k := by omega
  rw [hk', Nat.mod_self, pow_zero]
  have hp := h.neg_one_pow (α := ℝ)
  rw [← hk', pow_succ, mul_neg_one] at hp
  exact hp.symm

theorem alternating_shift {a : Fin 3} (ha : Even (n a)) (c : Fin 3) (x : Sites n) :
    alternating a (after c x) = if c = a then -alternating a x else alternating a x := by
  by_cases hc : c = a
  · subst c
    simp only [alternating, after, Function.update_self]
    exact cyclic_flip ha (x a)
  · simp only [alternating, after, Function.update_of_ne (Ne.symm hc), ite_eq_right hc]

theorem checker_shift {a b : Fin 3} (hab : a ≠ b) (ha : Even (n a)) (hb : Even (n b))
    (c : Fin 3) (x : Sites n) :
    checker a b (after c x) = if c = a ∨ c = b then -checker a b x else checker a b x := by
  rw [checker, alternating_shift ha, alternating_shift hb, checker]
  by_cases h : c = a
  · subst c
    simp [hab]
  · by_cases h' : c = b
    · subst c
      simp [h]
    · simp [h, h']

def alternatingFlux (D : LinkArray n) (a b : Fin 3) : ℝ :=
  ∑ x, flux D a b x * checker a b x

/-- Prosty warunek na D zależny wyłącznie od strumienia v4. -/
def HasAlternatingFlux (D : LinkArray n) : Prop :=
  ∃ a b, a ≠ b ∧ Even (n a) ∧ Even (n b) ∧ alternatingFlux D a b ≠ 0

theorem alternatingFlux_eq (D : LinkArray n) {a b : Fin 3} (hab : a ≠ b)
    (ha : Even (n a)) (hb : Even (n b)) :
    alternatingFlux D a b =
      2 * ∑ x, (D a x - D b x) * checker a b x := by
  have hf (c : Fin 3) (hc : c = a ∨ c = b) (f : Sites n → ℝ) :
      (∑ x, f (after c x) * checker a b x) = -∑ x, f x * checker a b x := by
    have hh : (∑ x, f (after c x) * checker a b (after c x)) =
        ∑ x, f x * checker a b x :=
      Equiv.sum_comp (translation (n := n) c) (fun x => f x * checker a b x)
    simp_rw [checker_shift hab ha hb, ite_eq_left hc, mul_neg, Finset.sum_neg_distrib] at hh
    exact neg_eq_iff_eq_neg.mp hh
  simp only [alternatingFlux, flux, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hf a (Or.inl rfl) (D b), hf b (Or.inr rfl) (D a)]
  ring

theorem shifts_constant {α : Type*} (f : Sites n → α)
    (h : ∀ a x, f (after a x) = f x) (x : Sites n) : f x = f 0 := by
  have hstep (a : Fin 3) (y : Sites n) (k : ℕ) :
      f (Function.update y a (y a + (k : Fin (n a)))) = f y := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := h a (Function.update y a (y a + (k : Fin (n a))))
      rw [after, Function.update_self, Function.update_idem, ih] at hh
      rw [Nat.cast_succ, ← add_assoc, hh]
  have hzero (a : Fin 3) (y : Sites n) : f (Function.update y a 0) = f y := by
    have hh := hstep a y (-y a).val
    rwa [Fin.cast_val_eq_self, add_neg_cancel] at hh
  have hfix : Function.update (Function.update (Function.update x 0 0) 1 0) 2 0 = 0 := by
    funext a
    fin_cases a <;> simp
  rw [← hfix, hzero, hzero, hzero]

theorem checker_factor {a b : Fin 3} (hab : a ≠ b) (ha : Even (n a)) (hb : Even (n b))
    (f : Sites n → ℂ)
    (h : ∀ c x, f (after c x) = if c = a ∨ c = b then -f x else f x) (x : Sites n) :
    f x = (checker a b x : ℂ) * f 0 := by
  have hi (c : Fin 3) (y : Sites n) :
      (checker a b (after c y) : ℂ) * f (after c y) = (checker a b y : ℂ) * f y := by
    rw [checker_shift hab ha hb, h]
    split <;> simp
  have hh := shifts_constant (fun y => (checker a b y : ℂ) * f y) hi x
  have hz : checker a b (0 : Sites n) = 1 := by simp [checker, alternating]
  change (checker a b x : ℂ) * f x = (checker a b (0 : Sites n) : ℂ) * f 0 at hh
  rw [hz, Complex.ofReal_one, one_mul] at hh
  rw [← hh, ← mul_assoc, sign_sq (checker_sq _ _ _), one_mul]

end SeedCore.V5.B7Wilson
