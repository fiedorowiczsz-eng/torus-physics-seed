import SeedCore.V5.Unification.UniData
import Mathlib.Data.ZMod.Defs

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

open scoped Fin.CommRing

/-!
Maps run from the larger periodic lattice to the smaller one. Every labelled
outgoing edge must map to the corresponding edge. Incoming edges then follow
from invertibility. No regularity of the fibres is an extra assumption.
-/

structure Cover (n l : Fin 3 → ℕ) [∀ a, NeZero (n a)] [∀ a, NeZero (l a)] where
  site : Sites n → Sites l
  forward : ∀ a x, site (after a x) = after a (site x)

variable {n l k : Fin 3 → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (l a)] [∀ a, NeZero (k a)]

theorem Cover.backward (p : Cover n l) (a : Fin 3) (x : Sites n) :
    p.site (before a x) = before a (p.site x) := by
  have h := congrArg (before a) (p.forward a (before a x))
  rw [after_before, before_after] at h
  exact h.symm

def Cover.comp (p : Cover n l) (r : Cover l k) : Cover n k where
  site x := r.site (p.site x)
  forward a x := by rw [p.forward, r.forward]

/-- Displacement by a natural number of steps along one axis. -/
def advance (a : Fin 3) (j : ℕ) (x : Sites n) : Sites n :=
  Function.update x a (x a + (j : Fin (n a)))

theorem advance_zero (a : Fin 3) (x : Sites n) : advance a 0 x = x := by
  simp [advance]

theorem advance_succ (a : Fin 3) (j : ℕ) (x : Sites n) :
    advance a (j+1) x = after a (advance a j x) := by
  simp [advance, after, add_assoc]

theorem Cover.advance_site (p : Cover n l) (a : Fin 3) (j : ℕ) (x : Sites n) :
    p.site (advance a j x) = advance a j (p.site x) := by
  induction j with
  | zero => rw [advance_zero, advance_zero]
  | succ j ih => rw [advance_succ, p.forward, ih, advance_succ]

/-- The order of the target shift must divide that of the source shift. -/
theorem Cover.divides (p : Cover n l) (a : Fin 3) : l a ∣ n a := by
  have h := congrFun (p.advance_site a (n a) 0) a
  have he : advance a (n a) (0 : Sites n) = 0 := by
    rw [advance, Fin.natCast_self, add_zero, Function.update_eq_self]
  rw [he, advance, Function.update_self] at h
  have hn : (↑(n a) : Fin (l a)) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  apply Nat.dvd_of_mod_eq_zero
  simpa only [Fin.val_natCast, Fin.val_zero] using congrArg Fin.val hn

/-- Projection by reducing each coordinate, including the wrap-around bond. -/
def reduce (h : ∀ a, l a ∣ n a) : Cover n l where
  site x a := ((x a).val : Fin (l a))
  forward a x := by
    funext j
    by_cases hj : j = a
    · subst j
      simp only [after, Function.update_self]
      apply Fin.ext
      rw [Fin.val_natCast, Fin.val_add, Fin.val_one', Nat.add_mod_mod,
        Nat.mod_mod_of_dvd _ (h a), Fin.val_add, Fin.val_natCast, Fin.val_one',
        Nat.add_mod_mod, Nat.mod_add_mod]
    · simp [after, hj]

theorem cover_iff : Nonempty (Cover n l) ↔ ∀ a, l a ∣ n a :=
  ⟨fun ⟨p⟩ => p.divides, fun h => ⟨reduce h⟩⟩

theorem reduced_origin (h : ∀ a, l a ∣ n a) : (reduce h).site 0 = 0 := by
  funext a
  simp [reduce]

omit [∀ a, NeZero (n a)] in
theorem two_divisors (h : Even (n 0)) : ∀ a, twoSites a ∣ n a := by
  intro a
  by_cases ha : a = 0
  · subst a
    exact even_iff_two_dvd.mp h
  · simp [twoSites, ha]

/-- On the base torus only axis 0 is nontrivial. -/
def parity (h : Even (n 0)) : Cover n twoSites := reduce (two_divisors h)

theorem parity_zero (h : Even (n 0)) : (parity h).site 0 = 0 := reduced_origin _

theorem parity_iff : Nonempty (Cover n twoSites) ↔ Even (n 0) :=
  ⟨fun ⟨p⟩ => even_iff_two_dvd.mpr (p.divides 0), fun h => ⟨parity h⟩⟩

theorem parity_twice (h : Even (n 0)) (x : Sites n) :
    (parity h).site (after 0 (after 0 x)) = (parity h).site x := by
  rw [Cover.forward, Cover.forward, twoSites_twice]


/-!
Fibre cardinality, surjectivity and summation follow from transitivity of
the translations. Neither a uniform degree nor a chosen section is needed.
-/

variable {n l : Fin 3 → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (l a)]

theorem shift_constant {α : Type} (f : Sites n → α)
    (hf : ∀ a x, f (after a x) = f x) (y : Sites n) : f y = f 0 := by
  have ha (a : Fin 3) (x : Sites n) (j : ℕ) : f (advance a j x) = f x := by
    induction j with
    | zero => rw [advance_zero]
    | succ j ih => rw [advance_succ, hf, ih]
  have hu (a : Fin 3) (x : Sites n) : f (Function.update x a (y a)) = f x := by
    have hc : (↑(y a - x a).val : Fin (n a)) = y a - x a := by
      apply Fin.ext
      rw [Fin.val_natCast, Nat.mod_eq_of_lt (Fin.isLt _)]
    have he := ha a x (y a - x a).val
    rw [advance, hc, add_comm, sub_add_cancel] at he
    exact he
  have he : Function.update (Function.update (Function.update (0 : Sites n) 0 (y 0))
      1 (y 1)) 2 (y 2) = y := by
    funext a
    fin_cases a <;> simp
  exact (congrArg f he).symm.trans ((hu 2 _).trans ((hu 1 _).trans (hu 0 _)))

def Cover.count (p : Cover n l) (y : Sites l) : ℕ :=
  ∑ x, if p.site x = y then 1 else 0

def Cover.degree (p : Cover n l) : ℕ := p.count 0

theorem Cover.uniform (p : Cover n l) (y : Sites l) : p.count y = p.degree := by
  apply shift_constant p.count _ y
  intro a z
  have he (x : Sites n) : p.site (after a x) = after a z ↔ p.site x = z := by
    rw [p.forward]
    exact (translation (n := l) a).injective.eq_iff
  have hs := Equiv.sum_comp (translation (n := n) a)
    (fun x => if p.site x = after a z then (1 : ℕ) else 0)
  rw [count, ← hs, count]
  exact Finset.sum_congr rfl fun x _ => if_congr (he x) rfl rfl

theorem Cover.positive (p : Cover n l) : 0 < p.degree := by
  rw [← p.uniform (p.site 0), count]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨0, Finset.mem_univ _, by simp⟩

theorem Cover.onto (p : Cover n l) : Function.Surjective p.site := by
  intro y
  by_contra hn
  have hh : p.count y = 0 := Finset.sum_eq_zero fun x _ => ite_eq_right (fun h => hn ⟨x,h⟩)
  exact (Nat.ne_of_gt p.positive) ((p.uniform y).symm.trans hh)

theorem Cover.sum (p : Cover n l) (f : Sites l → ℝ) :
    (∑ x, f (p.site x)) = (p.degree : ℝ) * ∑ y, f y := by
  calc
    _ = ∑ x : Sites n, ∑ y : Sites l, (if p.site x = y then (1 : ℝ) else 0) * f y := by
      simp
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_mul, ← p.uniform y, count]
      simp

theorem Cover.card (p : Cover n l) :
    Fintype.card (Sites n) = p.degree * Fintype.card (Sites l) := by
  have h := p.sum (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

end SeedCore.V5.PullGrid
