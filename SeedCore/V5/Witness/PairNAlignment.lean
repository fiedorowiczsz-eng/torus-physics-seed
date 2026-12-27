import SeedCore.V5.Witness.PairNChirality
import SeedCore.V5.YangMills.B1RestrictMixed

/-!
# Testy nieabelowe dla całego sektora

Ortogonalność jest punktowa, a zerowanie współczynników mieszanych
dotyczy dowolnej pary węzłów. Nie zależy od potencjału ani od znaku q.
Pełne prawo Gaussa wynika z prawa L5 i testu gęstości.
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
open SeedCore.V5.B1Restrict

variable {n : Fin 3 → ℕ} {u : SeedPair} {q lam v : ℝ}

theorem Split.orthogonal {P D : DiracField n} (hs : Split P D) (x y : Sites n) :
    diracInner (P x) (D y) = 0 := by
  simp [diracInner, hs.1 x, hs.2 y, pairInner]

theorem Split.mixed {P D : DiracField n} (hs : Split P D) (a : Fin 3) (x y : Sites n) :
    mixedCoeff 0 a (P x) (D y) = 0 ∧ mixedCoeff 0 a (D x) (P y) = 0 := by
  simp [mixedCoeff, diracInner, hop, hs.1 x, hs.2 y, hs.2 x, hs.1 y, pauli_vanish,
    pairInner]

theorem Split.density {P D : DiracField n} (hs : Split P D) (hu : normSq u = 1) :
    densityAligned u (join u P D) :=
  (densityAligned_iff hu P D).mpr (fun x => hs.orthogonal x x)

variable [∀ a, NeZero (n a)] {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem Split.current {X Y : DiracField n} (hs : Split X Y) (hu : normSq u = 1)
    (q : ℝ) (A : LinkArray n) : currentAligned u 0 (embed u q A) (join u X Y) := by
  apply (currentAligned_iff hu 0 q A X Y).mpr
  intro a x
  rw [(hs.mixed a x (after a x)).1, (hs.mixed a x (after a x)).2, star_zero]

theorem aligned_of_initial (hu : normSq u = 1) (hv : lam = 0 ∨ v ^ 2 = 1)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (h₀ : Split (P 0) (D 0)) (t : ℝ) :
    currentAligned u 0 (embed u q (A t)) (paired u P D t) ∧
    densityAligned u (paired u P D t) ∧
    scalarBalanced u lam v 0 (paired u P D t) := by
  have hs := split_preserved hu h h₀ t
  exact ⟨hs.current hu q (A t), hs.density hu,
    (scalarBalanced_zero hu lam v _).mpr hv⟩

theorem gauss_of_initial (hu : normSq u = 1)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (h₀ : Split (P 0) (D 0)) (b : Sites n → ℝ)
    (hg : jrGauss u q b (paired u P D 0, A 0, E 0) = 0) (t : ℝ) :
    gaussLaw q (axisSite u b) (embed u q (A t)) (axisLinks u (E t))
      (constantHiggs u) 0 (paired u P D t) := by
  have hd := (split_preserved hu h h₀ t).density hu
  have hh := (jrGauss_conserved hu h b t 0).trans hg
  intro x K hK
  have hz (L : Mat2) : colourPair 0 L = 0 := by simp [colourPair]
  rw [Pi.zero_apply, hz, mul_zero, sub_zero, gauss_split hu, hh, Pi.zero_apply,
    hd x K hK, sub_self, mul_zero, mul_zero, zero_add]

theorem gauss_without_background (hu : normSq u = 1)
    (h : embeddedJRMaxwell u 0 0 0 q (paired u P D) A E)
    (h₀ : Split (P 0) (D 0))
    (hg : jrGauss u q 0 (paired u P D 0, A 0, E 0) = 0) (t : ℝ) :
    gaussLaw q 0 (embed u q (A t)) (axisLinks u (E t))
      (constantHiggs u) 0 (paired u P D t) := by
  have hz : axisSite (n := n) u 0 = 0 := by funext x; simp [axisSite]
  have hh := gauss_of_initial hu h h₀ 0 hg t
  rw [hz] at hh
  exact hh

end SeedCore.V5.PairN
