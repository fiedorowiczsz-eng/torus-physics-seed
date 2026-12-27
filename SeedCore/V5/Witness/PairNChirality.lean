import SeedCore.V5.Witness.PairNData

/-!
# Niezmienniczość chiralności z danych początkowych

Rzut na składowe P_R,D_L zachowuje samo równanie materii w dowolnym A(t).
Zatem obie odrzucone normy są oddzielnie stałe. Rzutowanemu dubletowi nie
przypisujemy równania Maxwella z niezmienionym źródłem.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

def keepR (X : DiracField n) : DiracField n := fun x => (0, (X x).2)
def keepL (X : DiracField n) : DiracField n := fun x => ((X x).1, 0)

theorem split_iff_projections (P D : DiracField n) :
    Split P D ↔ keepR P = 0 ∧ keepL D = 0 := by
  simp [Split, funext_iff, keepR, keepL, Prod.mk_eq_zero]

theorem pauli_vanish (a : Fin 3) : pauli a 0 = 0 := by
  simpa only [zero_smul] using pauli_smul a 0 0

variable [∀ a, NeZero (n a)] {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem weyl_vanish (s q : ℝ) (A : LinkArray n) (x : Sites n) :
    weylKin s q A (fun _ => 0) x = 0 := by
  simp [weylKin, covDiff, pauli_vanish]

theorem project_evolution (hu : normSq u = 1)
    (h : jrEvolution 0 0 0 (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (paired u P D)) :
    jrEvolution 0 0 0 (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (paired u (fun t => keepR (P t)) (fun t => keepL (D t))) := by
  obtain ⟨hp,hd⟩ := (jrEvolution_iff hu 0 0 0 q A P D).mp h
  apply (jrEvolution_iff hu 0 0 0 q A (fun t => keepR (P t)) (fun t => keepL (D t))).mpr
  constructor
  · intro t x
    have hh := hp t x
    simp only [keepR, chiralDW_zero, diracWilsonH, massWilsonOp, Complex.ofReal_zero,
      zero_div, zero_smul, add_zero, weyl_vanish, SpinDeriv, Prod.smul_fst, Prod.smul_snd,
      smul_zero] at hh ⊢
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hh.2.2⟩
  · intro t x
    have hh := hd t x
    simp only [keepL, neg_zero, chiralDW_zero, diracWilsonH, massWilsonOp, Complex.ofReal_zero,
      zero_div, zero_smul, add_zero, weyl_vanish, SpinDeriv, Prod.smul_fst, Prod.smul_snd,
      smul_zero] at hh ⊢
    exact ⟨hh.1, hh.2.1, hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem excluded_norms (hu : normSq u = 1)
    (h : jrEvolution 0 0 0 (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (paired u P D)) (s t : ℝ) :
    (∑ x, normSq (P s x).2) = (∑ x, normSq (P t x).2) ∧
    (∑ x, normSq (D s x).1) = (∑ x, normSq (D t x).1) := by
  have hh := jrBranch_norms hu (project_evolution hu h) s t
  simpa [keepR, keepL, diracDensity, normSq] using hh

theorem split_iff (hu : normSq u = 1)
    (h : jrEvolution 0 0 0 (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (paired u P D)) (s t : ℝ) :
    Split (P s) (D s) ↔ Split (P t) (D t) := by
  obtain ⟨hp,hd⟩ := jrBranch_zero_iff hu (project_evolution hu h) s t
  rw [split_iff_projections, split_iff_projections]
  exact and_congr hp hd

theorem split_preserved (hu : normSq u = 1)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (h₀ : Split (P 0) (D 0)) (t : ℝ) : Split (P t) (D t) :=
  (split_iff hu h.1 0 t).mp h₀

end SeedCore.V5.PairN
