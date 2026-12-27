import SeedCore.V5.Witness.PullGridFields
import SeedCore.L3_LatticeHodge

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

variable {n l : Fin 3 → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (l a)]

/-- Return times on an axis depend on the *lattice* length. -/
theorem advance_return (a : Fin 3) (j : ℕ) (x : Sites n) :
    advance a j x = x ↔ n a ∣ j := by
  constructor
  · intro h
    have he := congrFun h a
    rw [advance, Function.update_self] at he
    have hn : (↑j : Fin (n a)) = 0 := add_left_cancel (he.trans (add_zero _).symm)
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Fin.val_natCast, Fin.val_zero] using congrArg Fin.val hn
  · intro h
    have hn : (↑j : Fin (n a)) = 0 := by
      apply Fin.ext
      rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_zero_of_dvd h]
    rw [advance, hn, add_zero, Function.update_eq_self]

theorem advance_comm (a b : Fin 3) (j : ℕ) (x : Sites n) :
    advance a j (after b x) = after b (advance a j x) := by
  induction j with
  | zero => rw [advance_zero, advance_zero]
  | succ j ih =>
    rw [advance_succ, ih, advance_succ, SeedCore.L3_LatticeHodge.after_comm]

def shift (a : Fin 3) (j : ℕ) : Cover n n where
  site x := advance a j x
  forward b x := advance_comm a b j x

theorem Cover.ext {p q : Cover n l} (h : ∀ x, p.site x = q.site x) : p = q := by
  cases p with
  | mk f hf =>
    cases q with
    | mk g hg =>
      have he : f = g := funext h
      subst g
      rfl

theorem Cover.translation_formula (p : Cover n l) (x : Sites n) :
    p.site x = p.site 0 + (reduce p.divides).site x := by
  have he := shift_constant (fun y => p.site y - (reduce p.divides).site y)
    (fun a y => by
      rw [p.forward, Cover.forward]
      funext i
      by_cases hi : i = a
      · subst i
        simp [after]
      · simp [after, hi]) x
  rw [reduced_origin, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

/-- All fibres in the large lattice carry the same local state as their
image. This identity concerns the entire world, including momenta. -/
theorem Cover.periodic {ι : Type} (p : Cover n l) (s : World l ι)
    (a : Fin 3) (j : ℕ) (h : l a ∣ j) :
    (shift a j).world (p.world s) = p.world s := by
  change ((shift a j).comp p).world s = p.world s
  apply congrArg (fun u : Cover n l => u.world s)
  apply Cover.ext
  intro x
  exact (p.advance_site a j x).trans ((advance_return a j (p.site x)).mpr h)

/-- For side lengths at least three, the incoming and outgoing neighbours
are distinct, and neither of them is the starting vertex. -/
def Separated (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop :=
  ∀ (a : Fin 3) (x : Sites n),
    after a x ≠ x ∧ before a x ≠ x ∧ after a x ≠ before a x

theorem separated_of_long (h : ∀ a, 2 < n a) : Separated n := by
  intro a x
  have h₁ : after a x ≠ x := by
    intro he
    have hd : n a ∣ 1 := (advance_return a 1 x).mp (by
      rw [show (1 : ℕ) = 0+1 by rfl, advance_succ, advance_zero, he])
    exact (not_le_of_gt (show 1 < n a by have := h a; omega)) (Nat.le_of_dvd (by decide) hd)
  refine ⟨h₁, ?_, ?_⟩
  · intro hb
    have he := after_before a x
    rw [hb] at he
    exact h₁ he
  intro he
  have hd : n a ∣ 2 := (advance_return a 2 x).mp (by
    rw [show (2 : ℕ) = (0+1)+1 by rfl, advance_succ, advance_succ, advance_zero, he,
      after_before])
  exact (not_le_of_gt (h a)) (Nat.le_of_dvd (by decide) hd)


theorem Separated.coord {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (h : Separated n)
    (a : Fin 3) (x : Sites n) : (after a x) a ≠ x a := by
  intro he
  apply (h a x).1
  funext i
  by_cases hi : i = a
  · subst i
    exact he
  · simp [after, hi]

/-- Every elementary plaquette in two different directions has four
distinct vertices, including plaquettes crossing a periodic seam. -/
theorem Separated.face (h : Separated n) {a b : Fin 3} (hab : a ≠ b) (x : Sites n) :
    [x, after a x, after a (after b x), after b x].Nodup := by
  have ha := (h a x).1
  have hb := (h b x).1
  have hc : after a x ≠ after b x := by
    intro he
    apply h.coord a x
    rw [he, after, Function.update_of_ne hab]
  have hd : after a (after b x) ≠ x := by
    intro he
    have hh := congrFun he b
    change (after a (after b x)) b = x b at hh
    rw [after, Function.update_of_ne hab.symm] at hh
    exact h.coord b x hh
  have he : after a x ≠ after a (after b x) := by
    intro he
    exact hb ((translation (n := n) a).injective he.symm)
  simp [ha.symm, hb.symm, hc, hd.symm, he, (h a (after b x)).1]

/-- A concrete 36-site lattice, with 18 lifts of each slab site. -/
def box : Fin 3 → ℕ := fun a => (if a = 0 then 3 else 2) + 1

instance box_neZero (a : Fin 3) : NeZero (box a) := by unfold box; infer_instance

theorem box_even : Even (box 0) := ⟨2, rfl⟩

theorem box_separated : Separated box := separated_of_long (by intro a; fin_cases a <;> decide)

theorem box_card : Fintype.card (Sites box) = 36 := by
  rw [Fintype.card_pi, Fin.prod_univ_three, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rfl

theorem two_card : Fintype.card (Sites twoSites) = 2 := by
  simp [Sites, Fintype.card_pi, Fin.prod_univ_three, twoSites]

theorem box_degree : (parity box_even).degree = 18 := by
  have hc := (parity box_even).card
  rw [box_card, two_card] at hc
  omega

theorem box_not_two (a : Fin 3) (x : Sites box) : after a (after a x) ≠ x := by
  intro hx
  exact (box_separated a x).2.2 (by
    have h := congrArg (before a) hx
    rwa [before_after] at h)

end SeedCore.V5.PullGrid
