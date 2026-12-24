import SeedCore.L0_Seed
import SID_Canonical.Act0_UnifiedPrimitives
import SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
import SeedAlternatives

/-!
# Operator Diraca w zadanym polu łączy na torusie

Definicje wprowadzają dwie niezależne pary Ziarna, masę m, sprzężenie q,
centralną różnicę i pole A. Własności tego operatora nie stanowią jeszcze
wyprowadzenia dynamiki Maxwella, mas cząstek ani granicy ciągłej.

1. 4-spinor `DiracSpinor := SeedPair × SeedPair` jako para spinorów Weyla `(ψ_L, ψ_R)`.
2. Macierze Pauliego `pauli : Fin 3 → SeedPair → SeedPair` realizowane przez `L0_Seed.linearStep`,
   z antykomutacją z operatorem Kramersa (`pauli_kramers`) i kowariancją klina z `linearStep_wedge`.
3. Sprzężenie ładunkowe `chargeConj (ψ_L, ψ_R) = (K ψ_R, -K ψ_L)` spełniające `C² = I`
   oraz dokładną tożsamość `diracH m (-q) A (C Ψ) = -C (diracH m q A Ψ)` przy wspólnym polu łączy A.
   Ta tożsamość łączy rozwiązania dwóch operatorów o przeciwnych wartościach q.
4. Dokładna lokalna kowariancja cechowania `U(1)` na dowolnej kracie okresowej `Sites n`.
5. Dokładna hermitowskość `diracH` na torusie oraz lokalne prawo ciągłości prądu
   `2 Im ⟨Ψ x, (H_D Ψ) x⟩ + div J^D x = 0` i globalne `∑ x, div J^D x = 0`.
6. Dokładna kratowa dyspersja Kleina–Gordona na modach płaskich torusa
   `H_D(m, q, 0)² Ψ_p = (sin² p₀ + sin² p₁ + sin² p₂ + m²) Ψ_p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace SeedCore.L4_DiracMaxwellBridge

open SeedCore L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedAlternatives
open scoped BigOperators

/-! ### 1. 4-spinor Weyla, iloczyn wewnętrzny i algebra Pauliego z `L0_Seed.linearStep` -/

abbrev DiracSpinor : Type := SeedPair × SeedPair

def pairInner (u v : SeedPair) : ℂ :=
  star u.1 * v.1 + star u.2 * v.2

def diracInner (Φ Ψ : DiracSpinor) : ℂ :=
  pairInner Φ.1 Ψ.1 + pairInner Φ.2 Ψ.2

def diracDensity (Ψ : DiracSpinor) : ℝ :=
  normSq Ψ.1 + normSq Ψ.2

/-- Trzy macierze Pauliego realizowane wprost jako `L0_Seed.linearStep`. -/
def pauli : Fin 3 → SeedPair → SeedPair
  | 0 => linearStep 0 1 1 0
  | 1 => linearStep 0 (-Complex.I) Complex.I 0
  | 2 => linearStep 1 0 0 (-1)

theorem pairInner_self (u : SeedPair) : pairInner u u = (normSq u : ℂ) := by
  simp only [pairInner, normSq, Complex.star_def, Complex.ofReal_add]
  rw [mul_comm _ u.1, mul_comm _ u.2, Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

theorem diracInner_self (Ψ : DiracSpinor) : diracInner Ψ Ψ = (diracDensity Ψ : ℂ) := by
  simp only [diracInner, diracDensity, pairInner_self, Complex.ofReal_add]

theorem pairInner_conj (u v : SeedPair) : star (pairInner u v) = pairInner v u := by
  simp only [pairInner, star_add, star_mul, star_star]

theorem pairInner_add_right (u v w : SeedPair) :
    pairInner u (v + w) = pairInner u v + pairInner u w := by
  simp only [pairInner, Prod.fst_add, Prod.snd_add]
  ring

theorem pairInner_sub_right (u v w : SeedPair) :
    pairInner u (v - w) = pairInner u v - pairInner u w := by
  simp only [pairInner, Prod.fst_sub, Prod.snd_sub]
  ring

theorem pairInner_smul_right (c : ℂ) (u v : SeedPair) :
    pairInner u (c • v) = c * pairInner u v := by
  simp only [pairInner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem pairInner_smul_left (c : ℂ) (u v : SeedPair) :
    pairInner (c • u) v = star c * pairInner u v := by
  simp only [pairInner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul]
  ring

theorem pauli_add (a : Fin 3) (u v : SeedPair) :
    pauli a (u + v) = pauli a u + pauli a v := by
  fin_cases a <;>
    apply Prod.ext <;>
    simp only [pauli, linearStep, Prod.fst_add, Prod.snd_add] <;> ring

theorem pauli_sub (a : Fin 3) (u v : SeedPair) :
    pauli a (u - v) = pauli a u - pauli a v := by
  fin_cases a <;>
    apply Prod.ext <;>
    simp only [pauli, linearStep, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem pauli_neg (a : Fin 3) (u : SeedPair) :
    pauli a (-u) = -pauli a u := by
  fin_cases a <;>
    apply Prod.ext <;>
    simp only [pauli, linearStep, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem pauli_smul (a : Fin 3) (c : ℂ) (u : SeedPair) :
    pauli a (c • u) = c • pauli a u := by
  fin_cases a <;>
    apply Prod.ext <;>
    simp only [pauli, linearStep, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem pauli_sq (a : Fin 3) (u : SeedPair) : pauli a (pauli a u) = u := by
  fin_cases a
  · apply Prod.ext <;> simp only [pauli, linearStep] <;> ring
  · apply Prod.ext <;> simp only [pauli, linearStep]
    · linear_combination -u.1 * Complex.I_sq
    · linear_combination -u.2 * Complex.I_sq
  · apply Prod.ext <;> simp only [pauli, linearStep] <;> ring

theorem pauli_anticomm {a b : Fin 3} (hab : a ≠ b) (u : SeedPair) :
    pauli a (pauli b u) + pauli b (pauli a u) = 0 := by
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | (
    apply Prod.ext <;>
    simp only [pauli, linearStep, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;>
    ring)

theorem pauli_hermitian (a : Fin 3) (u v : SeedPair) :
    pairInner u (pauli a v) = pairInner (pauli a u) v := by
  fin_cases a <;>
    simp only [pairInner, pauli, linearStep, star_add, star_mul, star_neg,
      star_zero, star_one, Complex.star_def, Complex.conj_I] <;> ring

/-- Każda macierz Pauliego odwraca znak klina `L0_Seed.canonicalWedge` (`det σ_a = -1`). -/
theorem pauli_wedge (a : Fin 3) (u v : SeedPair) :
    canonicalWedge (pauli a u) (pauli a v) = -canonicalWedge u v := by
  fin_cases a <;> simp only [pauli, linearStep_wedge]
  · ring
  · linear_combination canonicalWedge u v * Complex.I_sq
  · ring

/-! ### 2. Antyliniowość Kramersa i sprzężenie ładunkowe `C` -/

theorem kramers_add (u v : SeedPair) :
    kramersAntipode (u + v) = kramersAntipode u + kramersAntipode v := by
  apply Prod.ext <;> simp only [kramersAntipode, Prod.fst_add, Prod.snd_add, star_add]
  ring

theorem kramers_sub (u v : SeedPair) :
    kramersAntipode (u - v) = kramersAntipode u - kramersAntipode v := by
  apply Prod.ext <;> simp only [kramersAntipode, Prod.fst_sub, Prod.snd_sub, star_sub]
  ring

theorem kramers_neg (u : SeedPair) :
    kramersAntipode (-u) = -kramersAntipode u := by
  apply Prod.ext <;> simp only [kramersAntipode, Prod.fst_neg, Prod.snd_neg, star_neg]

theorem kramers_smul (c : ℂ) (u : SeedPair) :
    kramersAntipode (c • u) = star c • kramersAntipode u := by
  apply Prod.ext <;>
    simp only [kramersAntipode, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul] <;> ring

theorem kramers_twice (u : SeedPair) :
    kramersAntipode (kramersAntipode u) = -u := by
  apply Prod.ext <;>
    simp only [kramersAntipode, star_neg, star_star, Prod.fst_neg, Prod.snd_neg]

theorem kramers_normSq (u : SeedPair) :
    normSq (kramersAntipode u) = normSq u := by
  have h1 := act0_wedge_kramers_recovers_normSq u
  have h2 := act0_wedge_kramers_recovers_normSq (kramersAntipode u)
  rw [kramers_twice] at h2
  have hw : canonicalWedge (kramersAntipode u) (-u) = canonicalWedge u (kramersAntipode u) := by
    simp only [canonicalWedge, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [hw, h1] at h2
  exact (Complex.ofReal_injective h2).symm

/-- Wszystkie trzy macierze Pauliego antykomutują z operatorem Kramersa. -/
theorem pauli_kramers (a : Fin 3) (u : SeedPair) :
    pauli a (kramersAntipode u) = -kramersAntipode (pauli a u) := by
  fin_cases a <;>
    apply Prod.ext <;>
    simp only [pauli, linearStep, kramersAntipode, Prod.fst_neg, Prod.snd_neg,
      star_add, star_mul, star_neg, star_zero, star_one, Complex.star_def, Complex.conj_I] <;>
    ring

/-- Sprzężenie ładunkowe 4-spinora w reprezentacji Weyla: `C(ψ_L, ψ_R) = (K ψ_R, -K ψ_L)`. -/
def chargeConj (Ψ : DiracSpinor) : DiracSpinor :=
  (kramersAntipode Ψ.2, -kramersAntipode Ψ.1)

theorem chargeConj_involutive (Ψ : DiracSpinor) :
    chargeConj (chargeConj Ψ) = Ψ := by
  apply Prod.ext
  · simp only [chargeConj, kramers_neg, kramers_twice, neg_neg]
  · simp only [chargeConj, kramers_twice, neg_neg]

theorem chargeConj_density (Ψ : DiracSpinor) :
    diracDensity (chargeConj Ψ) = diracDensity Ψ := by
  simp only [diracDensity, chargeConj, normSq, Prod.fst_neg, Prod.snd_neg, norm_neg]
  have h1 := kramers_normSq Ψ.1
  have h2 := kramers_normSq Ψ.2
  unfold normSq at h1 h2
  linarith

/-! ### 3. Operator Diraca–Maxwella na okresowej kracie `Sites n` -/

abbrev DiracField (n : Fin 3 → ℕ) : Type := Sites n → DiracSpinor

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Symetryczna różnica kowariantna na kracie w kierunku osi `a`. -/
def covDiff (q : ℝ) (A : LinkArray n) (a : Fin 3)
    (ψ : Sites n → SeedPair) (x : Sites n) : SeedPair :=
  ((2 : ℂ)⁻¹) • (star (gridLink q A a x) • ψ (after a x) -
                 gridLink q A a (before a x) • ψ (before a x))

/-- Operator kinetyczny Weyla o chiralności `s ∈ {1, -1}` (`1` dla L, `-1` dla R). -/
def weylKin (s : ℝ) (q : ℝ) (A : LinkArray n)
    (ψ : Sites n → SeedPair) (x : Sites n) : SeedPair :=
  ∑ a : Fin 3, (-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x)

/-- Pełny dyskretny hamiltonian Diraca sprzężony z polem cechowania `A` i masą `m`. -/
def diracH (m q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) : DiracSpinor :=
  (weylKin 1 q A (fun y => (Ψ y).1) x + (m : ℂ) • (Ψ x).2,
   weylKin (-1) q A (fun y => (Ψ y).2) x + (m : ℂ) • (Ψ x).1)

/-- Lokalna transformacja cechowania `U(1)` dla pola 4-spinorowego i łączy `A`. -/
def gaugeSpinor (q : ℝ) (h : Sites n → ℝ) (Ψ : DiracField n) : DiracField n :=
  fun x => (fourierPhase (q * h x) • (Ψ x).1, fourierPhase (q * h x) • (Ψ x).2)

def gaugeLinks (h : Sites n → ℝ) (A : LinkArray n) : LinkArray n :=
  fun a x => A a x + (h (after a x) - h x)

theorem after_before (a : Fin 3) (x : Sites n) : after a (before a x) = x :=
  (translation (n := n) a).apply_symm_apply x

theorem before_after (a : Fin 3) (x : Sites n) : before a (after a x) = x :=
  (translation (n := n) a).symm_apply_apply x

/-- **Prawo 1 (Lokalna kowariancja cechowania U(1)):**
`H_D(m, q, A + ∇h) (G_{q,h} Ψ) = G_{q,h} (H_D(m, q, A) Ψ)`. -/
theorem diracH_gauge_covariant (m q : ℝ) (h : Sites n → ℝ)
    (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    diracH m q (gaugeLinks h A) (gaugeSpinor q h Ψ) x =
      gaugeSpinor q h (diracH m q A Ψ) x := by
  have hU_fwd (a : Fin 3) (y : Sites n) :
      star (gridLink q (gaugeLinks h A) a y) * fourierPhase (q * h (after a y)) =
        fourierPhase (q * h y) * star (gridLink q A a y) := by
    unfold gridLink gaugeLinks
    rw [show q * (A a y + (h (after a y) - h y)) =
          q * A a y + q * h (after a y) + -(q * h y) by ring,
        phase_add, phase_add, star_mul, star_mul, phase_neg, star_star]
    have hc : star (fourierPhase (q * h (after a y))) * fourierPhase (q * h (after a y)) = 1 := by
      rw [fourierPhase_eq, rot_star_mul_self]
    calc _

        = fourierPhase (q * h y) * star (fourierPhase (q * A a y)) *
            (star (fourierPhase (q * h (after a y))) * fourierPhase (q * h (after a y))) := by ring
      _ = fourierPhase (q * h y) * star (fourierPhase (q * A a y)) := by rw [hc, mul_one]
  have hU_bwd (a : Fin 3) (y : Sites n) :
      gridLink q (gaugeLinks h A) a (before a y) * fourierPhase (q * h (before a y)) =
        fourierPhase (q * h y) * gridLink q A a (before a y) := by
    unfold gridLink gaugeLinks
    rw [after_before,
        show q * (A a (before a y) + (h y - h (before a y))) =
          q * A a (before a y) + q * h y + -(q * h (before a y)) by ring,
        phase_add, phase_add, phase_neg]
    have hc : star (fourierPhase (q * h (before a y))) * fourierPhase (q * h (before a y)) = 1 := by
      rw [fourierPhase_eq, rot_star_mul_self]
    calc fourierPhase (q * A a (before a y)) * fourierPhase (q * h y) *
            star (fourierPhase (q * h (before a y))) * fourierPhase (q * h (before a y))
        = fourierPhase (q * h y) * fourierPhase (q * A a (before a y)) *
            (star (fourierPhase (q * h (before a y))) * fourierPhase (q * h (before a y))) := by ring
      _ = fourierPhase (q * h y) * fourierPhase (q * A a (before a y)) := by rw [hc, mul_one]
  have hCov (a : Fin 3) (ψ : Sites n → SeedPair) :
      covDiff q (gaugeLinks h A) a (fun y => fourierPhase (q * h y) • ψ y) x =
        fourierPhase (q * h x) • covDiff q A a ψ x := by
    unfold covDiff
    rw [smul_smul, smul_smul, hU_fwd, hU_bwd, ← smul_smul, ← smul_smul,
        ← smul_sub, smul_comm]
  have hKin (s : ℝ) (ψ : Sites n → SeedPair) :
      weylKin s q (gaugeLinks h A) (fun y => fourierPhase (q * h y) • ψ y) x =
        fourierPhase (q * h x) • weylKin s q A ψ x := by
    unfold weylKin
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCov, pauli_smul, smul_comm]
  apply Prod.ext
  · simp only [diracH, gaugeSpinor, hKin, smul_add]
    rw [smul_comm (m : ℂ)]
  · simp only [diracH, gaugeSpinor, hKin, smul_add]
    rw [smul_comm (m : ℂ)]

/-- **Prawo 2 (Sprzężenie ładunkowe `C` odwraca znak ładunku `q` w tym samym polu `A`):**
`H_D(m, -q, A) (C Ψ) = -C (H_D(m, q, A) Ψ)`. -/
theorem diracH_chargeConj (m q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    diracH m (-q) A (fun y => chargeConj (Ψ y)) x =
      -chargeConj (diracH m q A Ψ x) := by
  have hLinkNeg (a : Fin 3) (y : Sites n) :
      gridLink (-q) A a y = star (gridLink q A a y) := by
    unfold gridLink
    rw [neg_mul, phase_neg]
  have hCovK (a : Fin 3) (ψ : Sites n → SeedPair) :
      covDiff (-q) A a (fun y => kramersAntipode (ψ y)) x =
        kramersAntipode (covDiff q A a ψ x) := by
    unfold covDiff
    rw [kramers_smul, kramers_sub, kramers_smul, kramers_smul,
        hLinkNeg, hLinkNeg, star_star]
    have hHalf : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      simp
    rw [hHalf]
  have hKinK (s : ℝ) (ψ : Sites n → SeedPair) :
      weylKin s (-q) A (fun y => kramersAntipode (ψ y)) x =
        -kramersAntipode (weylKin (-s) q A ψ x) := by
    unfold weylKin
    have hSumK : ∀ (t : Finset (Fin 3)) (g : Fin 3 → SeedPair),
        kramersAntipode (∑ a ∈ t, g a) = ∑ a ∈ t, kramersAntipode (g a) := by
      intro t g
      classical
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        apply Prod.ext <;> simp [kramersAntipode]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, kramers_add, ih]
    rw [hSumK, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCovK, pauli_kramers, kramers_smul, smul_neg]
    have hc : star (-((-s : ℝ) : ℂ) * Complex.I) = -(s : ℂ) * Complex.I := by
      simp only [Complex.ofReal_neg, neg_neg, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hc]
  have hKinNeg (s : ℝ) (ψ : Sites n → SeedPair) :
      weylKin s (-q) A (fun y => -kramersAntipode (ψ y)) x =
        kramersAntipode (weylKin (-s) q A ψ x) := by
    have hNegCov (a : Fin 3) :
        covDiff (-q) A a (fun y => -kramersAntipode (ψ y)) x =
          -covDiff (-q) A a (fun y => kramersAntipode (ψ y)) x := by
      unfold covDiff
      rw [smul_neg, smul_neg, neg_sub_neg, ← neg_sub, smul_neg]
    have hNegKin :
        weylKin s (-q) A (fun y => -kramersAntipode (ψ y)) x =
          -weylKin s (-q) A (fun y => kramersAntipode (ψ y)) x := by
      unfold weylKin
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hNegCov, pauli_neg, smul_neg]
    rw [hNegKin, hKinK, neg_neg]
  have hmStar : star (m : ℂ) = (m : ℂ) := by simp
  apply Prod.ext
  · simp only [diracH, chargeConj, Prod.fst_neg, hKinK, kramers_add, kramers_smul,
      hmStar, smul_neg, neg_add]

  · simp only [diracH, chargeConj, Prod.snd_neg, neg_neg, hKinNeg, kramers_add, kramers_smul, hmStar]

/-- **Prawo 3 (Hermitowskość operatora Diraca na skończonym torusie `Sites n`):**
`∑ x, ⟨Φ x, (H_D Ψ) x⟩ = ∑ x, ⟨(H_D Φ) x, Ψ x⟩`. -/
theorem diracH_hermitian (m q : ℝ) (A : LinkArray n) (Φ Ψ : DiracField n) :
    (∑ x : Sites n, diracInner (Φ x) (diracH m q A Ψ x)) =
      ∑ x : Sites n, diracInner (diracH m q A Φ x) (Ψ x) := by
  have hKinHerm (s : ℝ) (φ ψ : Sites n → SeedPair) :
      (∑ x : Sites n, pairInner (φ x) (weylKin s q A ψ x)) =
        ∑ x : Sites n, pairInner (weylKin s q A φ x) (ψ x) := by
    have hAxis (a : Fin 3) :
        (∑ x : Sites n, pairInner (φ x) ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x))) =
          ∑ x : Sites n, pairInner ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a φ x)) (ψ x) := by
      have hL :
          (∑ x : Sites n, pairInner (φ x) ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x))) =
            (-(s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ *
              ((∑ x : Sites n, star (gridLink q A a x) * pairInner (φ x) (pauli a (ψ (after a x)))) -
               (∑ x : Sites n, gridLink q A a (before a x) * pairInner (φ x) (pauli a (ψ (before a x))))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold covDiff
        rw [pauli_smul, pauli_sub, pauli_smul, pauli_smul,
            pairInner_smul_right, pairInner_smul_right, pairInner_sub_right,
            pairInner_smul_right, pairInner_smul_right]
        ring
      have hR :
          (∑ x : Sites n, pairInner ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a φ x)) (ψ x)) =
            ((s : ℂ) * Complex.I) * (2 : ℂ)⁻¹ *
              ((∑ x : Sites n, gridLink q A a x * pairInner (pauli a (φ (after a x))) (ψ x)) -
               (∑ x : Sites n, star (gridLink q A a (before a x)) *
                 pairInner (pauli a (φ (before a x))) (ψ x))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold covDiff
        have h1 : star (-(s : ℂ) * Complex.I) = (s : ℂ) * Complex.I := by
          simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          ring
        have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
        rw [pauli_smul, pauli_sub, pauli_smul, pauli_smul,
            pairInner_smul_left, pairInner_smul_left, h1, h2]
        simp only [pairInner, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, star_sub, star_mul, star_star]
        ring
      have hShift1 :
          (∑ x : Sites n, star (gridLink q A a x) * pairInner (φ x) (pauli a (ψ (after a x)))) =
            ∑ x : Sites n, star (gridLink q A a (before a x)) *
              pairInner (pauli a (φ (before a x))) (ψ x) := by
        rw [← Equiv.sum_comp (translation (n := n) a).symm]
        refine Finset.sum_congr rfl fun x _ => ?_
        change star (gridLink q A a (before a x)) *
          pairInner (φ (before a x)) (pauli a (ψ (after a (before a x)))) = _
        rw [after_before, pauli_hermitian]
      have hShift2 :
          (∑ x : Sites n, gridLink q A a (before a x) * pairInner (φ x) (pauli a (ψ (before a x)))) =
            ∑ x : Sites n, gridLink q A a x * pairInner (pauli a (φ (after a x))) (ψ x) := by
        rw [← Equiv.sum_comp (translation (n := n) a)]
        refine Finset.sum_congr rfl fun x _ => ?_
        change gridLink q A a (before a (after a x)) *
          pairInner (φ (after a x)) (pauli a (ψ (before a (after a x)))) = _
        rw [before_after, pauli_hermitian]
      rw [hL, hR, hShift1, hShift2]
      ring
    have hExpandL :
        (∑ x : Sites n, pairInner (φ x) (weylKin s q A ψ x)) =
          ∑ a : Fin 3, ∑ x : Sites n,
            pairInner (φ x) ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold weylKin
      simp only [pairInner, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add]
      ring
    have hExpandR :
        (∑ x : Sites n, pairInner (weylKin s q A φ x) (ψ x)) =
          ∑ a : Fin 3, ∑ x : Sites n,
            pairInner ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a φ x)) (ψ x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold weylKin
      simp only [pairInner, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, star_add]
      ring
    rw [hExpandL, hExpandR]
    exact Finset.sum_congr rfl fun a _ => hAxis a
  have hMass (x : Sites n) :
      pairInner (Φ x).1 ((m : ℂ) • (Ψ x).2) + pairInner (Φ x).2 ((m : ℂ) • (Ψ x).1) =
        pairInner ((m : ℂ) • (Φ x).2) (Ψ x).1 + pairInner ((m : ℂ) • (Φ x).1) (Ψ x).2 := by
    have hm : star (m : ℂ) = (m : ℂ) := by simp
    rw [pairInner_smul_right, pairInner_smul_right, pairInner_smul_left, pairInner_smul_left, hm]
    ring
  have hSplitL :
      (∑ x : Sites n, diracInner (Φ x) (diracH m q A Ψ x)) =
        (∑ x : Sites n, pairInner (Φ x).1 (weylKin 1 q A (fun y => (Ψ y).1) x)) +
        (∑ x : Sites n, pairInner (Φ x).2 (weylKin (-1) q A (fun y => (Ψ y).2) x)) +
        (∑ x : Sites n, (pairInner (Φ x).1 ((m : ℂ) • (Ψ x).2) +
                         pairInner (Φ x).2 ((m : ℂ) • (Ψ x).1))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diracInner, diracH, pairInner_add_right]
    ring
  have hSplitR :
      (∑ x : Sites n, diracInner (diracH m q A Φ x) (Ψ x)) =
        (∑ x : Sites n, pairInner (weylKin 1 q A (fun y => (Φ y).1) x) (Ψ x).1) +
        (∑ x : Sites n, pairInner (weylKin (-1) q A (fun y => (Φ y).2) x) (Ψ x).2) +
        (∑ x : Sites n, (pairInner ((m : ℂ) • (Φ x).2) (Ψ x).1 +
                         pairInner ((m : ℂ) • (Φ x).1) (Ψ x).2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diracInner, diracH, pairInner, Prod.fst_add, Prod.snd_add, star_add]
    ring
  rw [hSplitL, hSplitR, hKinHerm 1, hKinHerm (-1)]
  congr 1
  exact Finset.sum_congr rfl fun x _ => hMass x

/-! ### 4. Prąd Diraca i dokładne lokalne równanie ciągłości -/

def chiralLinkCurrent (s q : ℝ) (A : LinkArray n)
    (ψ : Sites n → SeedPair) : LinkArray n :=
  fun a x => s * (pairInner (ψ x) (pauli a (star (gridLink q A a x) • ψ (after a x)))).re

/-- Całkowity prąd 4-spinora Diraca na łączach kraty: `J^D = J_L - J_R`. -/
def diracCurrent (q : ℝ) (A : LinkArray n) (Ψ : DiracField n) : LinkArray n :=
  fun a x =>
    chiralLinkCurrent 1 q A (fun y => (Ψ y).1) a x +
    chiralLinkCurrent (-1) q A (fun y => (Ψ y).2) a x

/-- **Prawo 4 (Dokładne lokalne równanie ciągłości Diraca):**
Dla `i ∂_t Ψ = H_D Ψ` tempo zmiany gęstości `∂_t ρ_D = 2 Im ⟨Ψ, H_D Ψ⟩`
równa się dokładnie `-div J^D` w każdym węźle `x`. -/
theorem dirac_local_continuity (m q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    2 * (diracInner (Ψ x) (diracH m q A Ψ x)).im +
      divergence (diracCurrent q A Ψ) x = 0 := by
  have hChiral (s : ℝ) (ψ : Sites n → SeedPair) :
      2 * (pairInner (ψ x) (weylKin s q A ψ x)).im +
        divergence (chiralLinkCurrent s q A ψ) x = 0 := by
    have hAxis (a : Fin 3) :
        2 * (pairInner (ψ x) ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x))).im +
          diff a (chiralLinkCurrent s q A ψ a) x = 0 := by
      let z₁ : ℂ := pairInner (ψ x) (pauli a (star (gridLink q A a x) • ψ (after a x)))
      let z₂ : ℂ := pairInner (ψ x) (pauli a (gridLink q A a (before a x) • ψ (before a x)))
      have hTerm :
          pairInner (ψ x) ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x)) =
            (-(s : ℂ) * Complex.I) * ((2 : ℂ)⁻¹ * (z₁ - z₂)) := by
        unfold covDiff z₁ z₂
        rw [pauli_smul, pauli_sub, pairInner_smul_right, pairInner_smul_right, pairInner_sub_right]
      have hIm :
          2 * ((-(s : ℂ) * Complex.I) * ((2 : ℂ)⁻¹ * (z₁ - z₂))).im =
            -s * (z₁.re - z₂.re) := by
        have h2 : (2 : ℂ) * ((-(s : ℂ) * Complex.I) * ((2 : ℂ)⁻¹ * (z₁ - z₂))) =
            (-(s : ℂ) * Complex.I) * (z₁ - z₂) := by ring
        have h2im := congrArg Complex.im h2
        rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at h2im
        rw [h2im]
        simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re]
        ring

      have hz₂_re :
          z₂.re = (pairInner (ψ (before a x))
            (pauli a (star (gridLink q A a (before a x)) • ψ (after a (before a x))))).re := by
        have hStar :
            star z₂ = pairInner (ψ (before a x))
              (pauli a (star (gridLink q A a (before a x)) • ψ (after a (before a x)))) := by
          unfold z₂
          rw [pairInner_conj, pauli_smul, pairInner_smul_left, after_before,
              pauli_smul, pairInner_smul_right, pauli_hermitian]

        have hre := congrArg Complex.re hStar
        simpa only [Complex.star_def, Complex.conj_re] using hre
      rw [hTerm, hIm]
      unfold diff chiralLinkCurrent
      rw [← hz₂_re]
      ring
    have hSumIm :
        2 * (pairInner (ψ x) (weylKin s q A ψ x)).im =
          ∑ a : Fin 3, 2 * (pairInner (ψ x) ((-(s : ℂ) * Complex.I) • pauli a (covDiff q A a ψ x))).im := by
      unfold weylKin
      simp only [Fin.sum_univ_three, pairInner_add_right, Complex.add_im]
      ring
    rw [hSumIm, divergence, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a _ => hAxis a
  have hMassIm :
      (pairInner (Ψ x).1 ((m : ℂ) • (Ψ x).2) + pairInner (Ψ x).2 ((m : ℂ) • (Ψ x).1)).im = 0 := by
    rw [pairInner_smul_right, pairInner_smul_right, ← mul_add, ← pairInner_conj (Ψ x).1 (Ψ x).2]
    simp only [Complex.star_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.conj_im]
    ring
  have hDivAdd :
      divergence (diracCurrent q A Ψ) x =
        divergence (chiralLinkCurrent 1 q A (fun y => (Ψ y).1)) x +
        divergence (chiralLinkCurrent (-1) q A (fun y => (Ψ y).2)) x := by
    unfold divergence diracCurrent diff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hInnerIm :
      (diracInner (Ψ x) (diracH m q A Ψ x)).im =
        (pairInner (Ψ x).1 (weylKin 1 q A (fun y => (Ψ y).1) x)).im +
        (pairInner (Ψ x).2 (weylKin (-1) q A (fun y => (Ψ y).2) x)).im := by
    have hEq :
        diracInner (Ψ x) (diracH m q A Ψ x) =
          pairInner (Ψ x).1 (weylKin 1 q A (fun y => (Ψ y).1) x) +
          pairInner (Ψ x).2 (weylKin (-1) q A (fun y => (Ψ y).2) x) +
          (pairInner (Ψ x).1 ((m : ℂ) • (Ψ x).2) + pairInner (Ψ x).2 ((m : ℂ) • (Ψ x).1)) := by
      simp only [diracInner, diracH, pairInner_add_right]
      ring
    rw [hEq, Complex.add_im, Complex.add_im, hMassIm, add_zero]
  rw [hInnerIm, hDivAdd]
  linarith [hChiral 1 (fun y => (Ψ y).1), hChiral (-1) (fun y => (Ψ y).2)]

theorem dirac_global_divergence_zero (q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    ∑ x : Sites n, divergence (diracCurrent q A Ψ) x = 0 :=
  divergence_sum _

/-! ### 5. Dokładna kratowa dyspersja Kleina–Gordona na modach płaskich -/

def waveNum (k : Fin 3 → ℤ) (a : Fin 3) : ℝ :=
  (k a : ℝ) * (2 * Real.pi / (n a : ℝ))

def modePhase (k : Fin 3 → ℤ) (a : Fin 3) (x : Sites n) : ℂ :=
  ZMod.stdAddChar ((k a : ZMod (n a)) * ZMod.finEquiv (n a) (x a))

def planeWave (k : Fin 3 → ℤ) (x : Sites n) : ℂ :=
  ∏ b : Fin 3, modePhase k b x

def smulDirac (c : ℂ) (Ψ : DiracSpinor) : DiracSpinor :=
  (c • Ψ.1, c • Ψ.2)

def diracSymbol (m : ℝ) (p : Fin 3 → ℝ) (Ψ : DiracSpinor) : DiracSpinor :=
  ((∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a Ψ.1) + (m : ℂ) • Ψ.2,
   -(∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a Ψ.2) + (m : ℂ) • Ψ.1)

private theorem modePhase_after_self (k : Fin 3 → ℤ) (a : Fin 3) (x : Sites n) :
    modePhase k a (after a x) = rot (waveNum (n := n) k a) * modePhase k a x := by
  unfold modePhase after
  rw [Function.update_self, map_add, map_one, mul_add, mul_one,
      AddChar.map_add_eq_mul, mul_comm, sampled_rotation (n a) (k a)]
  rfl

private theorem planeWave_after (k : Fin 3 → ℤ) (a : Fin 3) (x : Sites n) :
    planeWave k (after a x) = rot (waveNum (n := n) k a) * planeWave k x := by
  have split (y : Sites n) : planeWave k y =
      modePhase k a y * ∏ b ∈ Finset.univ.erase a, modePhase k b y :=
    (Finset.mul_prod_erase _ (fun b => modePhase k b y) (Finset.mem_univ a)).symm
  rw [split, split, modePhase_after_self, mul_assoc]
  have rest : (∏ b ∈ Finset.univ.erase a, modePhase k b (after a x)) =
      ∏ b ∈ Finset.univ.erase a, modePhase k b x := by
    refine Finset.prod_congr rfl fun b hb => ?_
    unfold modePhase after
    rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
  rw [rest]

private theorem planeWave_before (k : Fin 3 → ℤ) (a : Fin 3) (x : Sites n) :
    planeWave k (before a x) = rot (-waveNum (n := n) k a) * planeWave k x := by
  have h := planeWave_after k a (before a x)
  rw [after_before] at h
  rw [h, ← mul_assoc, ← rot_reverse, rot_star_mul_self, one_mul]

private theorem rot_sin_diff (θ : ℝ) :
    (-(Complex.I)) * ((2 : ℂ)⁻¹ * (rot θ - rot (-θ))) = (Real.sin θ : ℂ) := by
  unfold rot
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  linear_combination -(Real.sin θ : ℂ) * Complex.I_sq

/-- Działanie swobodnego `diracH m q 0` na fali płaskiej sprowadza się do symbolu `diracSymbol`. -/
theorem diracH_free_planeWave (m q : ℝ) (k : Fin 3 → ℤ) (Ψ₀ : DiracSpinor) (x : Sites n) :
    diracH m q 0 (fun y => smulDirac (planeWave k y) Ψ₀) x =
      smulDirac (planeWave k x) (diracSymbol m (waveNum (n := n) k) Ψ₀) := by
  have hLink0 (a : Fin 3) (y : Sites n) : gridLink q 0 a y = 1 := by
    unfold gridLink
    simp only [Pi.zero_apply, mul_zero, arc_zero]
  have hKinFree (s : ℝ) (u : SeedPair) :
      weylKin s q 0 (fun y => planeWave k y • u) x =
        planeWave k x • (∑ a : Fin 3, ((s * Real.sin (waveNum (n := n) k a) : ℝ) : ℂ) • pauli a u) := by
    unfold weylKin
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold covDiff
    rw [hLink0, hLink0, star_one, one_smul, one_smul]
    dsimp only
    rw [planeWave_after, planeWave_before,
        ← sub_smul, smul_smul, pauli_smul, smul_smul, smul_smul]
    congr 1
    have hEq :
        (-(s : ℂ) * Complex.I) * ((2 : ℂ)⁻¹ * (rot (waveNum (n := n) k a) * planeWave k x -
          rot (-waveNum (n := n) k a) * planeWave k x)) =
        planeWave k x * ((s : ℂ) * ((-(Complex.I)) * ((2 : ℂ)⁻¹ *
          (rot (waveNum (n := n) k a) - rot (-waveNum (n := n) k a))))) := by ring
    rw [hEq, rot_sin_diff, Complex.ofReal_mul]
  apply Prod.ext
  · simp only [diracH, smulDirac, diracSymbol, hKinFree, one_mul, smul_add]
    rw [smul_comm (m : ℂ)]
  · simp only [diracH, smulDirac, diracSymbol, hKinFree, neg_one_mul, Complex.ofReal_neg,
      neg_smul, Finset.sum_neg_distrib, smul_add]
    rw [smul_comm (m : ℂ)]

/-- Kwadrat symbolu Diraca daje dokładnie kratową relację Kleina–Gordona. -/
theorem diracSymbol_sq (m : ℝ) (p : Fin 3 → ℝ) (Ψ : DiracSpinor) :
    diracSymbol m p (diracSymbol m p Ψ) =
      smulDirac (((∑ a : Fin 3, Real.sin (p a) ^ 2 + m ^ 2 : ℝ) : ℂ)) Ψ := by
  have hWeylSq (u : SeedPair) :
      (∑ a : Fin 3, (Real.sin (p a) : ℂ) •
        pauli a (∑ b : Fin 3, (Real.sin (p b) : ℂ) • pauli b u)) =
      (((∑ a : Fin 3, Real.sin (p a) ^ 2 : ℝ) : ℂ)) • u := by
    rcases u with ⟨u₁, u₂⟩
    apply Prod.ext <;>
      simp only [Fin.sum_univ_three, pauli, linearStep,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_pow]
    · linear_combination -(Real.sin (p 1) : ℂ) ^ 2 * u₁ * Complex.I_sq
    · linear_combination -(Real.sin (p 1) : ℂ) ^ 2 * u₂ * Complex.I_sq
  have hWeylLin (u v : SeedPair) :
      (∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a (u + v)) =
      (∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a u) +
      (∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pauli_add, smul_add]
  have hWeylNeg (u : SeedPair) :
      (∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a (-u)) =
      -(∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pauli_neg, smul_neg]
  have hWeylSmul (c : ℂ) (u : SeedPair) :
      (∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a (c • u)) =
      c • (∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a u) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pauli_smul, smul_comm]
  apply Prod.ext
  · simp only [diracSymbol, smulDirac, hWeylLin, hWeylSq, hWeylSmul,
      smul_add, smul_neg, smul_smul, Complex.ofReal_add, Complex.ofReal_pow, add_smul]
    rw [sq]
    abel
  · simp only [diracSymbol, smulDirac, hWeylLin, hWeylNeg, hWeylSq, hWeylSmul,
      smul_add, smul_smul, neg_add, neg_neg, Complex.ofReal_add, Complex.ofReal_pow, add_smul]
    rw [sq]
    abel

/-- **Prawo 5 (Kratowa dyspersja Kleina–Gordona na kracie):**
`H_D(m, q, 0)² Ψ_p = (sin² p₀ + sin² p₁ + sin² p₂ + m²) Ψ_p`. -/
theorem diracH_free_klein_gordon (m q : ℝ) (k : Fin 3 → ℤ) (Ψ₀ : DiracSpinor) (x : Sites n) :
    diracH m q 0 (diracH m q 0 (fun y => smulDirac (planeWave k y) Ψ₀)) x =
      smulDirac (((∑ a : Fin 3, Real.sin (waveNum (n := n) k a) ^ 2 + m ^ 2 : ℝ) : ℂ))
        (smulDirac (planeWave k x) Ψ₀) := by
  have h1 : diracH m q (0 : LinkArray n) (fun y => smulDirac (planeWave k y) Ψ₀) =
      fun y => smulDirac (planeWave k y) (diracSymbol m (waveNum (n := n) k) Ψ₀) :=
    funext (diracH_free_planeWave m q k Ψ₀)
  rw [h1, diracH_free_planeWave, diracSymbol_sq]
  apply Prod.ext <;> simp only [smulDirac] <;> rw [smul_comm]

end Lattice

#print axioms dirac_global_divergence_zero
#print axioms pauli_wedge
#print axioms chargeConj_involutive
#print axioms chargeConj_density
#print axioms diracH_gauge_covariant
#print axioms diracH_chargeConj
#print axioms diracH_hermitian
#print axioms dirac_local_continuity
#print axioms diracH_free_klein_gordon

end SeedCore.L4_DiracMaxwellBridge
