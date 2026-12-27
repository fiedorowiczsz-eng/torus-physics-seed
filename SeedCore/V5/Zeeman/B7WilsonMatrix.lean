import SeedCore.V5.Zeeman.B7WilsonBase

/-!
# B7.2. Elementy macierzowe i prąd na łączach

Zachowujemy pełny element zespolony, również poza przekątną. Wkład z łącza
wstecznego staje się sprzężeniem po zmianie zmiennej na torusie.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem dWeyl_neg (q : ℝ) (A D : LinkArray n) (u : WeylField n) (x : Sites n) :
    dWeyl (-1) q A D u x = -dWeyl 1 q A D u x := by
  unfold dWeyl
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

theorem dWeyl_smul (s q : ℝ) (A D : LinkArray n) (c : ℂ) (u : WeylField n) (x : Sites n) :
    dWeyl s q A D (c • u) x = c • dWeyl s q A D u x := by
  unfold dWeyl
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : dCov q A D a (c • u) x = c • dCov q A D a u x := by
    unfold dCov
    rw [Pi.smul_apply, Pi.smul_apply, smul_comm _ c, smul_comm (dLink _ _ _ _ _) c,
      ← smul_sub, smul_comm _ c]
  rw [h, pauli_smul, smul_comm _ c]

theorem dKinetic_anticomm (q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    dKinetic q A D (betaD Ψ) = -betaD (dKinetic q A D Ψ) := by
  funext x
  change (dWeyl 1 q A D (right Ψ) x, dWeyl (-1) q A D (left Ψ) x) =
    (-(dWeyl (-1) q A D (right Ψ) x), -(dWeyl 1 q A D (left Ψ) x))
  rw [dWeyl_neg, dWeyl_neg, neg_neg]

theorem dWilson_comm (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    dWilson r q A D (betaD Ψ) = betaD (dWilson r q A D Ψ) := rfl

theorem dKinetic_smul (q : ℝ) (A D : LinkArray n) (c : ℂ) (Ψ : DiracField n) :
    dKinetic q A D (c • Ψ) = c • dKinetic q A D Ψ := by
  funext x
  exact Prod.ext (dWeyl_smul 1 q A D c (left Ψ) x)
    (dWeyl_smul (-1) q A D c (right Ψ) x)

/-- Zerowanie między dowolnymi dwoma polami z tego samego sektora β. -/
theorem chiral_kinetic_zero (q : ℝ) (A D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Φ Ψ : DiracField n} (hΦ : Chiral s Φ) (hΨ : Chiral s Ψ) :
    innerD Φ (dKinetic q A D Ψ) = 0 := by
  have he := congrArg (innerD Φ) (dKinetic_anticomm q A D Ψ)
  have hn : ∀ Ω : DiracField n, innerD Φ (-Ω) = -innerD Φ Ω := by
    intro Ω
    simpa only [neg_one_smul, neg_one_mul] using innerD_smul (-1) Φ Ω
  unfold Chiral at hΦ hΨ
  rw [hΨ, dKinetic_smul, innerD_smul, hn, innerD_beta, hΦ, innerD_smul_left,
    show star (s : ℂ) = s by simp] at he
  have h0 : (s : ℂ) * innerD Φ (dKinetic q A D Ψ) = 0 := by
    linear_combination he / 2
  exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (sign_ne hs))

/-- Forma skierowana. Liniowa w v, antyliniowa w u. -/
def lapForward (q : ℝ) (A D : LinkArray n) (u v : WeylField n) : ℂ :=
  ∑ a, ∑ x, star (dLink q A D a x) * pairInner (u x) (v (after a x))

private theorem backward_reindex (U : Phases n) (u v : WeylField n) (a : Fin 3) :
    (∑ x, U a (before a x) * pairInner (u x) (v (before a x))) =
      star (∑ x, star (U a x) * pairInner (v x) (u (after a x))) := by
  rw [← Equiv.sum_comp (translation (n := n) a), star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change U a (before a (after a x)) *
    pairInner (u (after a x)) (v (before a (after a x))) = _
  rw [before_after, star_mul, star_star, pairInner_conj, mul_comm]

theorem dLap_form (q : ℝ) (A D : LinkArray n) (u v : WeylField n) :
    (∑ x, pairInner (u x) (dLap q A D v x)) =
      -lapForward q A D u v - star (lapForward q A D v u) := by
  let f (a : Fin 3) (x : Sites n) :=
    -(star (dLink q A D a x) * pairInner (u x) (v (after a x))) -
    dLink q A D a (before a x) * pairInner (u x) (v (before a x))
  have hl (x : Sites n) : pairInner (u x) (dLap q A D v x) = ∑ a, f a x := by
    have hn (p z : SeedPair) : pairInner p (-z) = -pairInner p z := by
      simpa only [neg_one_smul, neg_one_mul] using pairInner_smul_right (-1) p z
    simp only [dLap, Fin.sum_univ_three, pairInner_add_right, pairInner_sub_right,
      hn, pairInner_smul_right, f]
  simp_rw [hl]
  rw [Finset.sum_comm, lapForward, lapForward, star_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold f
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, backward_reindex (dLink q A D) u v a]

/-- β zamienia lewe i prawe składowe dokładnie jak w v4. -/
def wilsonForward (q : ℝ) (A D : LinkArray n) (Φ Ψ : DiracField n) : ℂ :=
  ∑ a, ∑ x, star (dLink q A D a x) * diracInner (Φ x) (betaD Ψ (after a x))

theorem wilsonForward_split (q : ℝ) (A D : LinkArray n) (Φ Ψ : DiracField n) :
    wilsonForward q A D Φ Ψ = lapForward q A D (left Φ) (right Ψ) +
      lapForward q A D (right Φ) (left Ψ) := by
  simp only [wilsonForward, lapForward, diracInner, betaD, left, right, mul_add,
    Finset.sum_add_distrib]

/-- Jawny wzór seskwiliniowy z poprawką Wilsona w całym bloku zdegenerowanym. -/
theorem dWilson_form (r q : ℝ) (A D : LinkArray n) (Φ Ψ : DiracField n) :
    innerD Φ (dWilson r q A D Ψ) =
      -((r / 2 : ℝ) : ℂ) * (wilsonForward q A D Φ Ψ + star (wilsonForward q A D Ψ Φ)) := by
  have hex : innerD Φ (dWilson r q A D Ψ) =
      ((r / 2 : ℝ) : ℂ) * (∑ x, pairInner (left Φ x) (dLap q A D (right Ψ) x)) +
      ((r / 2 : ℝ) : ℂ) * (∑ x, pairInner (right Φ x) (dLap q A D (left Ψ) x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg₂ (· + ·) (pairInner_smul_right _ _ _) (pairInner_smul_right _ _ _)
  rw [hex, dLap_form, dLap_form, wilsonForward_split, wilsonForward_split, star_add]
  ring

theorem chiral_dH_form (r q : ℝ) (A D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Φ Ψ : DiracField n} (hΦ : Chiral s Φ) (hΨ : Chiral s Ψ) :
    innerD Φ (dH r q A D Ψ) =
      -((r / 2 : ℝ) : ℂ) * (wilsonForward q A D Φ Ψ + star (wilsonForward q A D Ψ Φ)) := by
  rw [dH, innerD_add, chiral_kinetic_zero q A D hs hΦ hΨ, zero_add, dWilson_form]

private theorem zadd (r : ℝ) (z : ℂ) :
    -((r / 2 : ℝ) : ℂ) * (z + star z) = ((-r * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem dre (a : ℝ) (z w : ℂ) :
    (star ((a : ℂ) * Complex.I * z) * w).re = a * (star z * w).im := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- Suma zespolona jest rzeczywista. Znak wynika z U* na łączu do przodu. -/
theorem dWilson_current (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    innerD Ψ (dWilson r q A D Ψ) =
      ((-q * linkSum D (wilsonLinkCurrent r q A Ψ) : ℝ) : ℂ) := by
  rw [dWilson_form, zadd]
  apply congrArg Complex.ofReal
  simp only [wilsonForward, linkSum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [dLink, dre]
  simp only [wilsonLinkCurrent, diracInner, betaD, pairInner_smul_right, ← mul_add]
  ring

theorem wilsonLink_chiral (r q : ℝ) (A : LinkArray n) {s : ℝ} {Ψ : DiracField n}
    (hc : Chiral s Ψ) (a : Fin 3) (x : Sites n) :
    wilsonLinkCurrent r q A Ψ a x = s * r * orbital q A Ψ a x := by
  have hz : pairInner (Ψ x).1 (star (gridLink q A a x) • (Ψ (after a x)).2) +
      pairInner (Ψ x).2 (star (gridLink q A a x) • (Ψ (after a x)).1) =
      (s : ℂ) * (star (gridLink q A a x) * diracInner (Ψ x) (Ψ (after a x))) := by
    rw [pairInner_smul_right, pairInner_smul_right, ← mul_add]
    change star (gridLink q A a x) * diracInner (Ψ x) (betaD Ψ (after a x)) = _
    unfold Chiral at hc
    rw [hc, Pi.smul_apply]
    simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right]
    ring
  rw [wilsonLinkCurrent, hz, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, orbital]
  ring

theorem chiral_dWilson (r q : ℝ) (A D : LinkArray n) {s : ℝ} {Ψ : DiracField n}
    (hc : Chiral s Ψ) :
    innerD Ψ (dWilson r q A D Ψ) = (shift s r q A D Ψ : ℂ) := by
  rw [dWilson_current, shift]
  apply congrArg Complex.ofReal
  simp only [linkSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [wilsonLink_chiral r q A hc]
  ring

theorem chiral_dH (r q : ℝ) (A D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Ψ : DiracField n} (hc : Chiral s Ψ) :
    innerD Ψ (dH r q A D Ψ) = (shift s r q A D Ψ : ℂ) := by
  rw [dH, innerD_add, chiral_kinetic_zero q A D hs hc hc, zero_add, chiral_dWilson r q A D hc]

theorem chiral_dH_zero_iff (r q : ℝ) (A D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Ψ : DiracField n} (hc : Chiral s Ψ) :
    innerD Ψ (dH r q A D Ψ) = 0 ↔
      r = 0 ∨ q = 0 ∨ linkSum D (orbital q A Ψ) = 0 := by
  rw [chiral_dH r q A D hs hc, Complex.ofReal_eq_zero]
  simp only [shift, mul_eq_zero, neg_eq_zero, sign_ne hs, false_or, or_assoc]

theorem chiral_dH_ne_iff (r q : ℝ) (A D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    {Ψ : DiracField n} (hc : Chiral s Ψ) :
    innerD Ψ (dH r q A D Ψ) ≠ 0 ↔
      r ≠ 0 ∧ q ≠ 0 ∧ linkSum D (orbital q A Ψ) ≠ 0 := by
  simp only [ne_eq, chiral_dH_zero_iff r q A D hs hc, not_or]

end SeedCore.V5.B7Wilson
