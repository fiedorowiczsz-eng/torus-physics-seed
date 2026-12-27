import SeedCore.V5.Witness.PairNData
import SeedCore.L5_DiscreteIntegrator
import SeedCore.V5.YangMills.B1RestrictFlat

/-!
# Próba ze zwykłym sprzężeniem ładunkowym C z v4

Operator C łączy prędkości o tym samym znaku. Wskutek przeciwnych
ładunków znika więc cały prąd elektryczny, włącznie z częścią Wilsona.
Związek P = C D jest zachowany dla gY = 0 przy dowolnych m i r.
Dla startu z płaskimi A i E nie powstaje strumień magnetyczny.
Z modułu integratora korzystamy jedynie z liniowości hamiltonianu L4.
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
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.V5.B1Restrict (zero_flux_trajectory_iff)

theorem inner_antipodes (x y : SeedPair) :
    pairInner (kramersAntipode x) (kramersAntipode y) = star (pairInner x y) := by
  simp only [pairInner, kramersAntipode, star_neg, star_star, star_add, star_mul]
  ring

theorem inner_neg_left (x y : SeedPair) : pairInner (-x) y = -pairInner x y := by
  simp only [pairInner, Prod.fst_neg, Prod.snd_neg, star_neg]
  ring

theorem inner_neg_right (x y : SeedPair) : pairInner x (-y) = -pairInner x y := by
  simp only [pairInner, Prod.fst_neg, Prod.snd_neg]
  ring

theorem conjugate_smul (c : ℂ) (d : DiracSpinor) :
    chargeConj (c • d) = star c • chargeConj d := by
  apply Prod.ext <;> simp only [chargeConj, Prod.smul_fst, Prod.smul_snd, kramers_smul, smul_neg]

theorem conjugate_deriv {X : ℝ → DiracSpinor} {v : DiracSpinor} {t : ℝ}
    (h : SpinDeriv X v t) : SpinDeriv (fun s => chargeConj (X s)) (chargeConj v) t := by
  simp only [SpinDeriv, chargeConj, kramersAntipode, Prod.fst_neg, Prod.snd_neg, neg_neg]
  exact ⟨h.2.2.2.star.neg, h.2.2.1.star, h.2.1.star, h.1.star.neg⟩

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {m r q : ℝ}

def conjugate (D : DiracField n) : DiracField n := fun x => chargeConj (D x)

theorem conjugate_velocity (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonCurrent r (-q) A (conjugate D) = diracWilsonCurrent r q A D := by
  funext a x
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    conjugate, chargeConj, gridLink, neg_mul, phase_neg, star_star,
    pauli_smul, pauli_neg, pauli_kramers, pairInner_smul_right, inner_neg_left, inner_neg_right,
    inner_antipodes, neg_neg]
  simp
  ring

theorem conjugate_sources (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    (∀ x, jrChargeDensity u q (join u (conjugate D) D x) = 0) ∧
    jrChargeCurrent u r q (embed u q A) (join u (conjugate D) D) = 0 := by
  constructor
  · intro x
    rw [join, jrChargeDensity_mix hu, conjugate, chargeConj_density, sub_self, mul_zero]
  · rw [jrCharge_join hu, conjugate_velocity, neg_smul, neg_add_cancel]

variable {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem conjugate_preserved (hu : normSq u = 1)
    (h : jrEvolution m r 0 (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (paired u P D)) (hi : P 0 = conjugate (D 0)) (t : ℝ) :
    P t = conjugate (D t) := by
  obtain ⟨hp,hd⟩ := (jrEvolution_iff hu m r 0 q A P D).mp h
  simp only [chiralDW_zero, neg_zero] at hp hd
  let X := fun s => P s + (-1 : ℂ) • conjugate (D s)
  have he : jrEvolution m r 0 (fun s => embed u q (A s)) (fun _ _ => blochHiggs u)
      (paired u X D) := by
    apply (jrEvolution_iff hu m r 0 q A X D).mpr
    simp only [chiralDW_zero, neg_zero]
    refine ⟨?_,hd⟩
    intro s x
    have hc := conjugate_deriv (hd s x)
    rw [conjugate_smul, show star (-Complex.I) = Complex.I by simp] at hc
    have hh := (hp s x).linear hc 1 (-1)
    simp only [one_smul, neg_one_smul] at hh
    have hcH : diracWilsonH m r (-q) (A s) (conjugate (D s)) x =
        -chargeConj (diracWilsonH m r q (A s) (D s) x) :=
      diracWilsonH_chargeConj m r q (A s) (D s) x
    simp only [X, diracWilsonH_add, diracWilsonH_smul, Pi.add_apply, Pi.smul_apply, conjugate]
    rw [hcH]
    simp only [neg_one_smul, neg_neg, smul_add]
    rw [neg_smul Complex.I (chargeConj (diracWilsonH m r q (A s) (D s) x))]
    exact hh
  have hx : X 0 = 0 := by simp [X,hi]
  have hz := (jrBranch_zero_iff hu he 0 t).1.mp hx
  simpa only [X, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] using hz

theorem conjugate_no_excitation (hu : normSq u = 1)
    (h : embeddedJRMaxwell u m r 0 q (paired u P D) A E) (hi : P 0 = conjugate (D 0)) :
    (∀ t, P t = conjugate (D t) ∧
      (∀ x, jrChargeDensity u q (paired u P D t x) = 0) ∧
      jrChargeCurrent u r q (embed u q (A t)) (paired u P D t) = 0) ∧
    ((∀ t, flux (A t) = 0) ↔ flux (A 0) = 0 ∧ flux (E 0) = 0) := by
  have hr := conjugate_preserved hu h.1 hi
  have hs (t) : (∀ x, jrChargeDensity u q (paired u P D t x) = 0) ∧
      jrChargeCurrent u r q (embed u q (A t)) (paired u P D t) = 0 := by
    rw [paired,hr t]
    exact conjugate_sources hu r q (A t) (D t)
  refine ⟨fun t => ⟨hr t,hs t⟩,?_⟩
  rw [zero_flux_trajectory_iff (A := A) (E := E)
    (J := fun t => jrChargeCurrent u r q (embed u q (A t)) (paired u P D t)) h.2.1 h.2.2]
  exact and_congr_right fun _ => and_iff_left (fun t => by
    rw [(hs t).2]
    funext a b x
    exact flux_zero a b x)

end SeedCore.V5.PairN
