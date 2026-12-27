import SeedCore.V5.LiePotential.BchAEdges

/-!
# Łączny koszt wszystkich przecięć granic

Na każdej warstwie prostopadłej do trzeciej osi są cztery różne ściany
przecinające obie granice. Daje to ograniczenie rosnące proporcjonalnie
do liczby warstw, bez dodatkowego założenia o stałości podniesień.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {a b c : Fin 3}

def boundaryIndex (m : ℕ) [NeZero m] (p : Bool) : Fin m := if p then -1 else 0

theorem one_nonzero {m : ℕ} [NeZero m] (hm : 1 < m) : (1 : Fin m) ≠ 0 := by
  intro he
  have h := congrArg Fin.val he
  rw [Fin.val_one',Nat.mod_eq_of_lt hm,Fin.val_zero] at h
  exact Nat.one_ne_zero h

theorem boundary_injective {m : ℕ} [NeZero m] (hm : 1 < m) :
    Function.Injective (boundaryIndex m) := by
  intro p r
  cases p <;> cases r <;>
    simp [boundaryIndex,one_nonzero hm]

theorem crosses_boundary (ha : 1 < n a) {p : Bool} {x : Sites n}
    (he : x a = boundaryIndex (n a) p) : side a (after a x) = !side a x := by
  cases p <;> simp [side,after,he,boundaryIndex,one_nonzero ha]

def intersection (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (a b c : Fin 3)
    (j : Bool × Bool × Fin (n c)) : Sites n :=
  Function.update (Function.update (Function.update 0 c j.2.2)
    b (boundaryIndex (n b) j.2.1)) a (boundaryIndex (n a) j.1)

theorem intersection_injective (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 1 < n a) (hb : 1 < n b) : Function.Injective (intersection n a b c) := by
  intro i j he
  apply Prod.ext
  · apply boundary_injective ha
    simpa [intersection] using congrFun he a
  apply Prod.ext
  · apply boundary_injective hb
    simpa [intersection,Ne.symm hab] using congrFun he b
  simpa [intersection,Ne.symm hac,Ne.symm hbc] using congrFun he c

theorem injection_estimate {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y)
    (hi : Function.Injective f) (F : Y → ℝ) (hn : ∀ y, 0 ≤ F y)
    {d : ℝ} (hd : ∀ x, d ≤ F (f x)) : Fintype.card X * d ≤ ∑ y, F y := by
  classical
  calc
    _ = ∑ _ : X, d := by simp
    _ ≤ ∑ x, F (f x) := Finset.sum_le_sum fun x _ => hd x
    _ = ∑ y ∈ Finset.univ.image f, F y := (Finset.sum_image hi.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hn y)

/-- Oszacowanie uwzględnia wszystkie warstwy oraz obie orientacje ścian.
Na sześcianie o boku dwa z t = π/4 wynika q² E ≥ 144π²/625. -/
theorem layered_gap (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 1 < n a) (hb : 1 < n b) {t q : ℝ} (hp : 0 < t) (ht : t < Real.pi / 2)
    {P : Potential n} (hl : Lifts q (plateGauge a b t) 0 P) :
    2 * n c * (24 / 25 * t * Real.sin (2*t)) ^ 2 ≤ q ^ 2 * energy P := by
  let F : Sites n → ℝ := fun x => q^2 * lengthSq (curl P a b x)
  have hn (x : Sites n) : 0 ≤ F x := mul_nonneg (sq_nonneg q) (trPair_nonneg _)
  have hd (j : Bool × Bool × Fin (n c)) :
      (24 / 25 * t * Real.sin (2*t)) ^ 2 ≤ F (intersection n a b c j) := by
    refine edge_gap hab hp ht hl (crosses_boundary (p := j.1) ha ?_)
      (crosses_boundary (p := j.2.1) hb ?_)
    · simp [intersection]
    · simp [intersection,Ne.symm hab]
  have h := injection_estimate _ (intersection_injective hab hac hbc ha hb) F hn hd
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
    F,← Finset.mul_sum] at h
  have he := h.trans (mul_le_mul_of_nonneg_left (plane_le_energy P hab) (sq_nonneg q))
  linarith

end SeedCore.V5.BchA
