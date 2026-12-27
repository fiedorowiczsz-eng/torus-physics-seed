import SeedCore.V5.Witness.PairNMirror

/-!
# Niezmienniczość układu dwugatunkowego pod odbiciem

Zamiana gałęzi działa razem z odbiciem kierunku prądu. Sama zamiana
ładunków wymuszałaby zerowanie potencjału w zbiorze punktów stałych.
Tutaj składowa A₂ pozostaje swobodna.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ}

theorem reflected_flux {A : LinkArray n} (ha : AlongLinks A) (i j : Fin 3) (x : Sites n) :
    flux (reflectLinks A) i j x =
      if i = 2 ∨ j = 2 then flux A i j x else -flux A i j x := by
  by_cases hi : i = 2
  · subst i
    by_cases hj : j = 2
    · subst j
      simp [flux, reflectLinks]
    · simp [flux, reflectLinks, hj, (ha j).next x]
      ring
  · by_cases hj : j = 2
    · subst j
      simp [flux, reflectLinks, hi, (ha i).next x]
    · simp [flux, reflectLinks, hi, hj]
      ring

theorem reflected_magnetic {A : LinkArray n} (ha : AlongLinks A) (i : Fin 3) (x : Sites n) :
    magnetic (reflectLinks A) i x = reflectLinks (magnetic A) i x := by
  by_cases hi : i = 2
  · simp [magnetic, coDiv, diff, reflected_flux ha, hi, reflectLinks]
  · have hf : flux A i 2 (before 2 x) = flux A i 2 x := by
      simp only [flux, ← shift_after 2 i, after_before, ha _ x, ha _ (after i x),
        (ha i).next x]
    rw [reflectLinks, ite_eq_right hi, magnetic, magnetic, coDiv, coDiv, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 2
    · subst j
      simp [diff, reflected_flux ha, hf]
    · simp [diff, reflected_flux ha, hi, hj]
      ring

theorem sigma_z (p : SeedPair) : pauli 2 p = (p.1, -p.2) := by
  simp [pauli, linearStep]

variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem reflected_rate (ha : ∀ t, AlongLinks (A t)) (hp : ∀ t, Along (P t))
    (h : ∀ t x, SpinDeriv (fun s => P s x)
      ((-Complex.I) • diracWilsonH 0 0 (-q) (A t) (P t) x) t) (t : ℝ) (x : Sites n) :
    SpinDeriv (fun s => reflectSpin (P s) x)
      ((-Complex.I) • diracWilsonH 0 0 q (reflectLinks (A t)) (reflectSpin (P t)) x) t := by
  rw [reflected_dirac q (ha t) (hp t)]
  simp only [SpinDeriv, reflectSpin, sigma_z, Prod.smul_fst, Prod.smul_snd, smul_neg]
  obtain ⟨hl,hl',hr,hr'⟩ := h t x
  exact ⟨hr,hr'.neg,hl,hl'.neg⟩

theorem reflected_dynamics (h : DiracMaxwellTwoSpecies 0 0 q D P A E)
    (hd : ∀ t, Along (D t)) (hp : ∀ t, Along (P t)) (ha : ∀ t, AlongLinks (A t)) :
    DiracMaxwellTwoSpecies 0 0 q (fun t => reflectSpin (P t)) (fun t => reflectSpin (D t))
      (fun t => reflectLinks (A t)) (fun t => reflectLinks (E t)) := by
  refine ⟨reflected_rate (q := q) ha hp h.2.1, reflected_rate (q := -q) ha hd ?_,?_,?_⟩
  · rw [neg_neg]
    exact h.1
  · intro t a x
    by_cases hi : a = 2
    · simp only [reflectLinks, ite_eq_left hi]
      exact h.2.2.1 t a x
    · simp only [reflectLinks, ite_eq_right hi]
      exact (h.2.2.1 t a x).neg
  · intro t a x
    rw [reflected_magnetic (ha t), twoSpeciesCurrent, reflected_current q _ (hp t),
      reflected_current (-q) _ (hd t), neg_neg q]
    by_cases hi : a = 2
    · simp only [reflectLinks, ite_eq_left hi]
      refine (h.2.2.2 t a x).congr_deriv ?_
      unfold twoSpeciesCurrent
      ring
    · simp only [reflectLinks, ite_eq_right hi]
      refine (h.2.2.2 t a x).neg.congr_deriv ?_
      unfold twoSpeciesCurrent
      ring

theorem reflected_fixed (h : DiracMaxwellTwoSpecies 0 0 q D P A E)
    (hd : Along (D 0)) (hp : Along (P 0)) (ha : AlongLinks (A 0)) (he : AlongLinks (E 0))
    (hs : reflectSpin (P 0) = D 0) (hsA : reflectLinks (A 0) = A 0)
    (hsE : reflectLinks (E 0) = E 0) (t : ℝ) :
    reflectSpin (P t) = D t ∧ reflectSpin (D t) = P t ∧
    reflectLinks (A t) = A t ∧ reflectLinks (E t) = E t := by
  have hh := along_time h hd hp ha he
  have hdyn := reflected_dynamics h (fun t => (hh t).1) (fun t => (hh t).2.1)
    (fun t => (hh t).2.2.1)
  exact two_unique h hdyn hs (by rw [← hs, reflect_involutive]) hsA hsE t

end SeedCore.V5.PairN
