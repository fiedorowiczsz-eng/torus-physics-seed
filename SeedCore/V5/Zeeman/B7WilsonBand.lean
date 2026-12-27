import SeedCore.V5.Zeeman.B7WilsonBranchBand
import SeedCore.V5.Zeeman.B7WilsonEdges
import SeedCore.V5.Zeeman.B7WilsonHF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# B7.2. Pełne pasmo przy zmiennym tle i ostrość wykluczenia na krawędzi

Ograniczenia konieczne obowiązują dla każdego torusa i tła. Dostateczność
przy swobodnym wyborze tła jest konstruktywna na jednym torusie 2 × 2 × 2.
W każdym punkcie otwartego pasma świadek leży na dokładnej gałęzi
z niezerową pochodną. Nie zakłada się prostoty wartości własnej.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r q E s : ℝ}

theorem mass_at_zero_r {A : LinkArray n} {Ψ : DiracField n}
    (hs : s^2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ) (he : Eigen m 0 q A E Ψ) :
    s*E = m := by
  have hh := ((chiral_eigen_iff m 0 q A E hs hc).mp he).2
  have hm : massWilsonOp m 0 q A (left Ψ) = (m : ℂ) • left Ψ := by
    funext x
    simp [massWilsonOp]
  exact Complex.ofReal_injective
    ((smul_left_injective ℂ (left_ne hc hn)) (hh.symm.trans hm))

theorem response_interior {A D : LinkArray n} {Ψ : DiracField n}
    (hs : s^2 = 1) (hn : Ψ ≠ 0) (hc : Chiral s Ψ) (he : Eigen m r q A E Ψ)
    (hd : innerD Ψ (dH r q A D Ψ) ≠ 0) :
    r ≠ 0 ∧ q ≠ 0 ∧ 0 < (s*E-m)/r ∧ (s*E-m)/r < 6 := by
  obtain ⟨hr,hq,_⟩ := (chiral_dH_ne_iff r q A D hs hc).mp hd
  have h := chiral_band hr hs hn hc he
  rw [mul_div_assoc] at h
  refine ⟨hr,hq,lt_of_le_of_ne (by linarith [h.1]) ?_,lt_of_le_of_ne (by linarith [h.2]) ?_⟩
  · intro h0
    have hz := (div_eq_zero_iff.mp h0.symm).resolve_right hr
    exact hd (chiral_edge_zero hs hc he (Or.inl (sub_eq_zero.mp hz)) D)
  · intro h6
    have hh := (div_eq_iff hr).mp h6
    exact hd (chiral_edge_zero hs hc he (Or.inr (by linarith)) D)

namespace FreeSplit

private theorem choose_mass (hr : r ≠ 0) (h0 : 0 ≤ (s*E-m)/r) (h6 : (s*E-m)/r ≤ 6) :
    ∃ t : ℝ, (t = m ∨ t = m+2*r) ∧ 0 ≤ (s*E-t)/r ∧ (s*E-t)/r ≤ 4 ∧
      (0 < (s*E-m)/r ∧ (s*E-m)/r < 6 → 0 < (s*E-t)/r ∧ (s*E-t)/r < 4) := by
  rcases lt_or_ge ((s*E-m)/r) 4 with h | h
  · exact ⟨m,Or.inl rfl,h0,h.le,fun h' => ⟨h'.1,h⟩⟩
  · have hh : (s*E-(m+2*r))/r = (s*E-m)/r - 2 := by field_simp; ring
    exact ⟨m+2*r,Or.inr rfl,by linarith,by linarith,
      fun h' => ⟨by linarith,by linarith [h'.2]⟩⟩

private theorem energy_point (hs : s^2 = 1) (hr : r ≠ 0) (hq : q ≠ 0)
    (h0 : 0 ≤ (s*E-m)/r) (h4 : (s*E-m)/r ≤ 4) :
    ∃ B : ℝ, energy s 1 m r q B = E ∧
      (0 < (s*E-m)/r ∧ (s*E-m)/r < 4 → deriv (energy s 1 m r q) B ≠ 0) := by
  let y := (s*E-m)/r
  let B := Real.arcsin (1-y/2) / q
  have hy : 0 ≤ y ∧ y ≤ 4 := ⟨h0,h4⟩
  have hsin : Real.sin (q*B) = 1-y/2 := by
    rw [show q*B = Real.arcsin (1-y/2) from mul_div_cancel₀ _ hq]
    exact Real.sin_arcsin (by linarith [hy.2]) (by linarith [hy.1])
  refine ⟨B,?_,?_⟩
  · rw [energy, hsin]
    have hmul : r*y = s*E-m := mul_div_cancel₀ _ hr
    calc
      _ = s * (m + r*y) := by ring
      _ = E := by rw [hmul, show m+(s*E-m) = s*E by ring, ← mul_assoc, ← sq, hs, one_mul]
  · intro hi
    have hp : 0 < y ∧ y < 4 := hi
    have hc : Real.cos (q*B) ≠ 0 := by
      intro hz
      have hh := Real.sin_sq_add_cos_sq (q*B)
      rw [hsin,hz] at hh
      nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)]
    rw [(energy_hasDerivAt _ _ _ _ _ _).deriv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (sign_ne hs)) hr) one_ne_zero) hq) hc

/-- Punkt B leży na globalnej gałęzi o wektorze stałym. Pole na łączach
ma postać B • direction, z rzeczywistym parametrem B. -/
theorem band_branch (hs : s^2 = 1) (hr : r ≠ 0) (hq : q ≠ 0)
    (h0 : 0 ≤ (s*E-m)/r) (h6 : (s*E-m)/r ≤ 6) :
    ∃ (Ψ : DiracField cube) (L : ℝ → ℝ) (B : ℝ),
      Ψ ≠ 0 ∧ Chiral s Ψ ∧ (∀ b, Eigen m r q (field b) (L b) Ψ) ∧
      L B = E ∧ Differentiable ℝ L ∧
      (0 < (s*E-m)/r ∧ (s*E-m)/r < 6 → deriv L B ≠ 0) := by
  obtain ⟨t,ht,ht0,ht4,hi⟩ := choose_mass hr h0 h6
  obtain ⟨B,hB,hd⟩ := energy_point hs hr hq ht0 ht4
  have hdiff : Differentiable ℝ (energy s 1 t r q) :=
    fun b => (energy_hasDerivAt _ _ _ _ _ b).differentiableAt
  rcases ht with ht | ht
  · subst t
    exact ⟨state s 1,energy s 1 m r q,B,state_ne _ _,state_chiral hs 1,
      branch hs (Or.inl rfl) m r q,hB,hdiff,fun h => hd (hi h)⟩
  · subst t
    exact ⟨pack s (flipped (mode 1)),energy s 1 (m+2*r) r q,B,flipped_ne _,chiral_pack hs _,
      flipped_branch hs m r q,hB,hdiff,fun h => hd (hi h)⟩

theorem band_exists_iff (m r E : ℝ) (hs : s^2 = 1) (hq : q ≠ 0) :
    (∃ (A : LinkArray cube) (Ψ : DiracField cube),
      Ψ ≠ 0 ∧ Chiral s Ψ ∧ Eigen m r q A E Ψ) ↔
      (r = 0 ∧ s*E = m) ∨ (r ≠ 0 ∧ 0 ≤ (s*E-m)/r ∧ (s*E-m)/r ≤ 6) := by
  constructor
  · rintro ⟨A,Ψ,hn,hc,he⟩
    by_cases hr : r = 0
    · subst r
      exact Or.inl ⟨rfl,mass_at_zero_r hs hn hc he⟩
    have hh := chiral_band hr hs hn hc he
    rw [mul_div_assoc] at hh
    exact Or.inr ⟨hr,by linarith [hh.1],by linarith [hh.2]⟩
  · rintro (⟨rfl,h⟩ | ⟨hr,h0,h6⟩)
    · have hE : E = s*(m+2*0) := by
        rw [← h, mul_zero, add_zero, ← mul_assoc, ← sq, hs, one_mul]
      exact ⟨0,state s 1,state_ne _ _,state_chiral hs _,by
        rw [hE]; exact at_zero hs (Or.inl rfl) m 0 q⟩
    · obtain ⟨Ψ,L,B,hn,hc,he,hB,_⟩ := band_branch hs hr hq h0 h6
      exact ⟨field B,Ψ,hn,hc,hB ▸ he B⟩

theorem band_response_iff (m r q E : ℝ) {s : ℝ} (hs : s^2 = 1) :
    (∃ (A D : LinkArray cube) (Ψ : DiracField cube), Ψ ≠ 0 ∧ Chiral s Ψ ∧
      Eigen m r q A E Ψ ∧ innerD Ψ (dWilson r q A D Ψ) ≠ 0) ↔
      r ≠ 0 ∧ q ≠ 0 ∧ 0 < (s*E-m)/r ∧ (s*E-m)/r < 6 := by
  constructor
  · rintro ⟨A,D,Ψ,hn,hc,he,hd⟩
    apply response_interior (D := D) hs hn hc he
    rwa [dH, innerD_add, chiral_kinetic_zero q A D hs hc hc, zero_add]
  · rintro ⟨hr,hq,h0,h6⟩
    obtain ⟨Ψ,L,B,hn,hc,he,hB,_,hd⟩ := band_branch hs hr hq h0.le h6.le
    refine ⟨field B,direction,Ψ,hn,hc,hB ▸ he B,?_⟩
    have hh := hellmann_feynman (m := m) (r := r) (q := q) (Ψ := fun _ => Ψ)
      (field_hasDerivAt B) continuousAt_const hn (Filter.Eventually.of_forall he)
    intro hz
    apply hd ⟨h0,h6⟩
    rw [hh.deriv, dH, innerD_add, chiral_kinetic_zero q (field B) direction hs hc hc,
      hz, zero_add, Complex.zero_re, zero_div]

theorem zero_response_iff (m r q : ℝ) {s : ℝ} (hs : s^2 = 1) :
    (∃ (A D : LinkArray cube) (Ψ : DiracField cube), Ψ ≠ 0 ∧ Chiral s Ψ ∧
      Eigen m r q A 0 Ψ ∧ innerD Ψ (dWilson r q A D Ψ) ≠ 0) ↔
      r ≠ 0 ∧ q ≠ 0 ∧ 0 < (-m)/r ∧ (-m)/r < 6 := by
  rw [band_response_iff _ _ _ _ hs, mul_zero, zero_sub]

end FreeSplit

end SeedCore.V5.B7Wilson
