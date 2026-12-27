import Mathlib.Data.ZMod.Defs
import SeedCore.V5.Zeeman.B7WilsonTranslation
import SeedCore.V5.Zeeman.B7WilsonFreeNoGo
import SeedCore.V5.Zeeman.B7WilsonEdges
import SeedCore.V5.Zeeman.B7WilsonCurrent

/-!
# B7.2. Położenie chiralnych energii przy A = 0

Dwa zastosowania dowolnego przesunięcia są identycznością na chiralnym
wektorze własnym. Rzutowanie kolejno na charaktery trzech osi wykrywa
co najmniej jeden niezerowy składnik o tej samej energii. Wniosek o
energii jest więc ważny także dla superpozycji w widmie wielokrotnym.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {m r q E s : ℝ} {Ψ : DiracField n}

theorem free_period_two (hs : s ^ 2 = 1) (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ)
    (a : Fin 3) : translate a (translate a Ψ) = Ψ := by
  funext x
  change Ψ (after a (after a x)) = Ψ x
  rw [free_chiral_neighbors hs hc he, before_after]

theorem free_character (hs : s ^ 2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ)
    (he : Eigen m r q 0 E Ψ) (a : Fin 3) :
    ∃ (Φ : DiracField n) (e : ℝ), Φ ≠ 0 ∧ Chiral s Φ ∧ Eigen m r q 0 E Φ ∧
      (e = 1 ∨ e = -1) ∧ Parity a (e : ℂ) Φ ∧
      ∀ b c, Parity b c Ψ → Parity b c Φ := by
  by_cases hp : Ψ + translate a Ψ = 0
  · refine ⟨Ψ, -1, hn, hc, he, Or.inr rfl, ?_, fun _ _ h => h⟩
    rw [Parity, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
      eq_neg_iff_add_eq_zero, add_comm, hp]
  · have ht := he.translate_of (a := a) (fun _ _ => rfl)
    refine ⟨Ψ + translate a Ψ, 1, hp, ?_, he.add ht, Or.inl rfl, ?_,
      fun _ _ h => h.plus a⟩
    · change betaD Ψ + translate a (betaD Ψ) = (s : ℂ) • (Ψ + translate a Ψ)
      unfold Chiral at hc
      rw [hc, translate_smul, smul_add]
    · rw [Complex.ofReal_one]
      exact parity_plus (free_period_two hs hc he a)

theorem corner_energy (hs : s ^ 2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ)
    (he : Eigen m r q 0 E Ψ) {u v w : ℝ}
    (hu : Parity 0 (u : ℂ) Ψ) (hv : Parity 1 (v : ℂ) Ψ) (hw : Parity 2 (w : ℂ) Ψ) :
    s*E = m + r*(3-u-v-w) := by
  obtain ⟨hnbr,hm⟩ := (free_chiral_eigen_iff m r q E hs hc).mp he
  have hf : massWilsonOp m r q 0 (left Ψ) = ((m + r*(3-u-v-w) : ℝ) : ℂ) • left Ψ := by
    funext x
    have ha (a : Fin 3) (e : ℝ) (hp : Parity a (e : ℂ) Ψ) :
        (2 : ℂ) • left Ψ x - star (gridLink q 0 a x) • left Ψ (after a x) -
          gridLink q 0 a (before a x) • left Ψ (before a x) =
        ((2 : ℂ) - 2*e) • left Ψ x := by
      have hh : left Ψ (after a x) = (e : ℂ) • left Ψ x := congrArg Prod.fst (hp.apply x)
      rw [gridLink_zero, gridLink_zero, star_one, one_smul, one_smul, ← hnbr, hh, sub_smul,
        mul_smul, two_smul, two_smul]
      abel
    rw [massWilsonOp, wilsonLap, Fin.sum_univ_three, ha 0 u hu, ha 1 v hv, ha 2 w hw,
      ← add_smul, ← add_smul, smul_smul, ← add_smul, Pi.smul_apply]
    apply congrArg (fun c : ℂ => c • left Ψ x)
    push_cast
    ring
  exact Complex.ofReal_injective
    ((smul_left_injective ℂ (left_ne hc hn)) (hm.symm.trans hf))

theorem free_energy_cases (hs : s ^ 2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ)
    (he : Eigen m r q 0 E Ψ) :
    s*E = m ∨ s*E = m+2*r ∨ s*E = m+4*r ∨ s*E = m+6*r := by
  obtain ⟨U,u,hu,hcu,heu,su,pu,_⟩ := free_character hs hn hc he 0
  obtain ⟨V,v,hv,hcv,hev,sv,pv,kv⟩ := free_character hs hu hcu heu 1
  obtain ⟨W,w,hw,hcw,hew,sw,pw,kw⟩ := free_character hs hv hcv hev 2
  have h := corner_energy hs hw hcw hew (kw _ _ (kv _ _ pu)) (kw _ _ pv) pw
  rw [h]
  rcases su with rfl | rfl <;> rcases sv with rfl | rfl <;>
    rcases sw with rfl | rfl <;> ring_nf <;> simp

theorem free_nonzero_middle (hs : s ^ 2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ)
    (he : Eigen m r q 0 E Ψ) {D : LinkArray n} (hd : innerD Ψ (dH r q 0 D Ψ) ≠ 0) :
    s*E = m+2*r ∨ s*E = m+4*r := by
  rcases free_energy_cases hs hn hc he with h | h | h | h
  · exact (hd (chiral_edge_zero hs hc he (Or.inl h) D)).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (hd (chiral_edge_zero hs hc he (Or.inr h) D)).elim

theorem odd_anti_zero {a : Fin 3} (ha : Odd (n a)) (f : Sites n → ℝ)
    (hf : ∀ x, f (after a x) = -f x) (x : Sites n) : f x = 0 := by
  have h (k : ℕ) :
      f (Function.update x a (x a + (k : Fin (n a)))) = (-1 : ℝ)^k * f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hf (Function.update x a (x a + (k : Fin (n a))))
      rw [after, Function.update_self, Function.update_idem, ih] at hh
      rw [Nat.cast_succ, ← add_assoc, hh, pow_succ]
      ring
  have hh := h (n a)
  rw [Fin.natCast_self, add_zero, Function.update_eq_self, ha.neg_one_pow, neg_one_mul] at hh
  linarith

/-- Prąd naprzemienny o zerowej dywergencji potrzebuje co najmniej
dwóch osi, wzdłuż których naprzemienność jest możliwa. -/
theorem free_few_even_zero (hs : s ^ 2 = 1) (hc : Chiral s Ψ) (he : Eigen m r q 0 E Ψ)
    (a : Fin 3) (ho : ∀ b, b ≠ a → Odd (n b)) (D : LinkArray n) :
    innerD Ψ (dH r q 0 D Ψ) = 0 := by
  let J := diracWilsonCurrent r q 0 Ψ
  have ha (b : Fin 3) (x : Sites n) : J b (before b x) = -J b x := by
    unfold J
    rw [chiral_current r q 0 hs hc]
    simp only [Pi.smul_apply, free_orbital_anti hs hc he, smul_neg]
  have hrest (b : Fin 3) (hb : b ≠ a) (x : Sites n) : J b x = 0 := by
    refine odd_anti_zero (ho b hb) (J b) (fun y => ?_) x
    have h := ha b (after b y)
    rw [before_after] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm
  have hJ : J = 0 := by
    funext b x
    by_cases h : b = a
    · subst b
      have hdiv : (∑ c, (J c x - J c (before c x))) = 0 := he.current_div x
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
        (fun c _ hca => by rw [hrest c hca, hrest c hca, sub_zero]), ha] at hdiv
      change J a x = 0
      linarith
    · exact hrest b h x
  rw [dH_current, show diracWilsonCurrent r q 0 Ψ = 0 from hJ]
  simp [linkSum]

end SeedCore.V5.B7Wilson
