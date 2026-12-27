import SeedCore.L5_DiracMaxwellPhysics

/-!
# Translacja, półokres i inwersja kraty SEED

Kierunki łączy należą do zbioru dodatnich osi. Obraz krawędzi pod inwersją
należy więc czytać od poprzednika odwróconego węzła. Dotyczy to również
krat krótkich, gdy przedni i tylny sąsiad mogą się pokrywać.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Klasyfikacja wszystkich nietrywialnych przesunięć rzędu dwa na okręgu. -/
theorem period_two {N : ℕ} [NeZero N] (d : Fin N) :
    d ≠ 0 ∧ d + d = 0 ↔ Even N ∧ d.val = N / 2 := by
  have hn := NeZero.pos N
  have hd := d.isLt
  have hnz : d ≠ 0 ↔ d.val ≠ 0 := by
    rw [Ne, Ne, Fin.ext_iff, Fin.val_zero]
  rw [hnz, Fin.ext_iff, Fin.val_add, Fin.val_zero]
  constructor
  · rintro ⟨hne,he⟩
    by_cases h : d.val + d.val < N
    · rw [Nat.mod_eq_of_lt h] at he
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he
      exact ⟨⟨d.val,by omega⟩,by omega⟩
  · rintro ⟨⟨k,hk⟩,h⟩
    exact ⟨by omega,by rw [show d.val + d.val = N by omega, Nat.mod_self]⟩

def half (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (i : Fin 3) : Sites n :=
  Function.update 0 i ((n i / 2 : ℕ) : Fin (n i))

theorem half_properties (i : Fin 3) (he : Even (n i)) :
    half n i ≠ 0 ∧ half n i + half n i = 0 := by
  have hv : (half n i i).val = n i / 2 := by
    have := NeZero.pos (n i)
    rw [half, Function.update_self, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hd := (period_two (half n i i)).mpr ⟨he,hv⟩
  refine ⟨fun h => hd.1 (congrFun h i),?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    exact hd.2
  · simp [half, hj]

theorem half_action (i : Fin 3) (he : Even (n i)) (x : Sites n) :
    x + half n i ≠ x ∧ x + half n i + half n i = x := by
  obtain ⟨hne, hz⟩ := half_properties i he
  exact ⟨fun h => hne (add_left_cancel (h.trans (add_zero x).symm)),
    by rw [add_assoc, hz, add_zero]⟩

theorem shift_after (d : Sites n) (a : Fin 3) (x : Sites n) :
    after a x + d = after a (x + d) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [after, add_right_comm]
  · simp [after, hi]

theorem shift_before (d : Sites n) (a : Fin 3) (x : Sites n) :
    before a x + d = before a (x + d) := by
  have h := shift_after d a (before a x)
  rw [after_before] at h
  rw [h, before_after]

def mirror (a : Fin 3) (x : Sites n) : Sites n := before a (paritySite x)

theorem mirror_twice (a : Fin 3) (x : Sites n) : mirror a (mirror a x) = x := by
  rw [mirror, mirror, paritySite_before, paritySite_involutive, before_after]

theorem mirror_before (a : Fin 3) (x : Sites n) : mirror a (before a x) = paritySite x := by
  rw [mirror, paritySite_before, before_after]

def shiftLinks (d : Sites n) (A : LinkArray n) : LinkArray n := fun a x => A a (x + d)

theorem parityLinks_twice (A : LinkArray n) : parityLinks (parityLinks A) = A := by
  funext a x
  change - -A a (mirror a (mirror a x)) = _
  rw [mirror_twice, neg_neg]

theorem divergence_shift (d : Sites n) (E : LinkArray n) (x : Sites n) :
    divergence (shiftLinks d E) x = divergence E (x + d) := by
  simp only [divergence, diff, shiftLinks, shift_before]

theorem divergence_parity (E : LinkArray n) (x : Sites n) :
    divergence (parityLinks E) x = divergence E (paritySite x) := by
  unfold divergence
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [diff, parityLinks, paritySite_before, before_after]
  ring

theorem flux_shift (d : Sites n) (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    flux (shiftLinks d A) a b x = flux A a b (x + d) := by
  simp only [flux, shiftLinks, shift_after]

theorem magnetic_shift (d : Sites n) (A : LinkArray n) :
    magnetic (shiftLinks d A) = shiftLinks d (magnetic A) := by
  funext a x
  simp only [shiftLinks, magnetic, coDiv, diff, flux_shift, shift_before]

end SeedCore.V5.CPTest
