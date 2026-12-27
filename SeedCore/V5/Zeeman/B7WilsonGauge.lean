import SeedCore.V5.Zeeman.B7WilsonFreeFlux

/-!
# B7.2. Przeniesienie klasyfikacji na czyste cechowanie

Można zmienić tło o gradient h oraz kierunek o niezależny gradient p.
W drugim przypadku wykorzystujemy lokalne równanie ciągłości stanu
własnego. Nie utożsamiamy płaskiego połączenia o dowolnych holonomiach
z gradientem funkcji okresowej.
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

open SeedCore.L3_LatticeHodge

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {m r q E s : ℝ} {Ψ : DiracField n} {A : LinkArray n}

omit [∀ a, NeZero (n a)] in
theorem gauge_smul (q : ℝ) (h : Sites n → ℝ) (z : ℂ) (Ψ : DiracField n) :
    gaugeSpinor q h (z • Ψ) = z • gaugeSpinor q h Ψ := by
  funext x
  change fourierPhase (q*h x) • (z • Ψ x) = z • fourierPhase (q*h x) • Ψ x
  rw [smul_comm]

omit [∀ a, NeZero (n a)] in
theorem Chiral.gauge (hc : Chiral s Ψ) (q : ℝ) (h : Sites n → ℝ) :
    Chiral s (gaugeSpinor q h Ψ) := by
  change gaugeSpinor q h (betaD Ψ) = _
  unfold Chiral at hc
  rw [hc, gauge_smul]

omit [∀ a, NeZero (n a)] in
theorem gauge_ne (hn : Ψ ≠ 0) (q : ℝ) (h : Sites n → ℝ) :
    gaugeSpinor q h Ψ ≠ 0 := by
  intro hh
  apply hn
  funext x
  have hp : fourierPhase (q*h x) ≠ 0 := Complex.exp_ne_zero _
  have hx : fourierPhase (q*h x) • Ψ x = 0 := congrFun hh x
  exact (smul_eq_zero.mp hx).resolve_left hp

theorem Eigen.gauge (he : Eigen m r q A E Ψ) (h : Sites n → ℝ) :
    Eigen m r q (gaugeLinks h A) E (gaugeSpinor q h Ψ) := by
  unfold Eigen at *
  rw [funext (diracWilsonH_gauge_covariant m r q h A Ψ), he, gauge_smul]

theorem Eigen.gradient_add (he : Eigen m r q A E Ψ) (D : LinkArray n) (p : Sites n → ℝ) :
    innerD Ψ (dH r q A (D + gradient p) Ψ) = innerD Ψ (dH r q A D Ψ) := by
  have hp := he.gradient_no_go p
  have hadd (J : LinkArray n) : linkSum (D + gradient p) J =
      linkSum D J + linkSum (gradient p) J := by
    simp only [linkSum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [dH_current] at hp
  rw [dH_current, dH_current, hadd, mul_add, Complex.ofReal_add, hp, add_zero]

theorem undo_gradient (h : Sites n → ℝ) : gaugeLinks (-h) (gradient h) = 0 := by
  funext a x
  simp only [gaugeLinks, gradient, Pi.neg_apply, Pi.zero_apply]
  ring

theorem pure_gauge_transverse {D : LinkArray n} (hd : Transverse D)
    (h p : Sites n → ℝ) (hs : s^2 = 1) (hc : Chiral s Ψ) (he : Eigen m r q (gradient h) E Ψ) :
    innerD Ψ (dH r q (gradient h) (D + gradient p) Ψ) = 0 := by
  have he' := he.gauge (-h)
  rw [undo_gradient] at he'
  rw [he.gradient_add, ← dH_gauge_invariant r q (gradient h) D (-h), undo_gradient]
  exact free_transverse_matrix hd hs (hc.gauge q _) (hc.gauge q _) he'

theorem pure_gauge_response_iff (m r q E : ℝ) (D : LinkArray n)
    (h p : Sites n → ℝ) {s : ℝ} (hs : s^2 = 1) :
    (∃ Ψ : DiracField n, Ψ ≠ 0 ∧ Chiral s Ψ ∧ Eigen m r q (gradient h) E Ψ ∧
      innerD Ψ (dH r q (gradient h) (D + gradient p) Ψ) ≠ 0) ↔
      r ≠ 0 ∧ q ≠ 0 ∧ HasAlternatingFlux D ∧
        (s*E = m+2*r ∨ s*E = m+4*r ∧ ∀ c, Even (n c)) := by
  rw [← free_response_iff m r q E D hs]
  constructor
  · rintro ⟨U,hn,hc,he,hd⟩
    have he' := he.gauge (-h)
    rw [undo_gradient] at he'
    rw [he.gradient_add, ← dH_gauge_invariant r q (gradient h) D (-h), undo_gradient] at hd
    exact ⟨gaugeSpinor q (-h) U,gauge_ne hn q _,hc.gauge q _,he',hd⟩
  · rintro ⟨U,hn,hc,he,hd⟩
    have hg : gaugeLinks h (0 : LinkArray n) = gradient h := by
      funext a x
      simp only [gaugeLinks, gradient, Pi.zero_apply, zero_add]
    rw [← hg]
    exact ⟨gaugeSpinor q h U,gauge_ne hn q _,hc.gauge q _,he.gauge h,by
      rwa [(he.gauge h).gradient_add, dH_gauge_invariant]⟩

end SeedCore.V5.B7Wilson
