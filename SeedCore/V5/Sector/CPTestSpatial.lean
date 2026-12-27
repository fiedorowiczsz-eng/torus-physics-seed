import SeedCore.V5.Sector.CPTestLattice
import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Symetrie całego dwugatunkowego układu L5 w czasie rzeczywistym

Pracujemy na State2 = ((D,P),(A,E)), czyli w odwrotnej kolejności gałęzi
niż join u P D. Obrót H_u ma znaki (−,+) w tej kolejności. Obejmuje
wspólną fazę −i dołączoną do elementu SU(2) i H_u.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def shiftSpin (d : Sites n) (D : DiracField n) : DiracField n := fun x => D (x + d)

theorem shift_H (d : Sites n) (m r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonH m r q (shiftLinks d A) (shiftSpin d D) =
      shiftSpin d (diracWilsonH m r q A D) := by
  funext x
  simp only [diracWilsonH, shiftSpin, weylKin, covDiff, massWilsonOp, wilsonLap, gridLink,
    shiftLinks, shift_after, shift_before]

theorem shift_current (d : Sites n) (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonCurrent r q (shiftLinks d A) (shiftSpin d D) =
      shiftLinks d (diracWilsonCurrent r q A D) := by
  funext a x
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    shiftSpin, gridLink, shiftLinks, shift_after]

theorem spin_neg_H (m r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonH m r q A (-D) = -diracWilsonH m r q A D := by
  simpa only [neg_one_smul] using diracWilsonH_smul m r q A (-1) D

theorem spin_neg_current (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonCurrent r q A (-D) = diracWilsonCurrent r q A D := by
  funext a x
  simp [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    pauli_neg, pairInner]

def TwoFlow (m r q : ℝ) (z : ℝ → State2 n) : Prop :=
  DiracMaxwellTwoSpecies m r q (fun t => (z t).1.1) (fun t => (z t).1.2)
    (fun t => (z t).2.1) (fun t => (z t).2.2)

def trans (d : Sites n) (s : State2 n) : State2 n :=
  ((shiftSpin d s.1.1, shiftSpin d s.1.2), (shiftLinks d s.2.1, shiftLinks d s.2.2))

def spatial (s : State2 n) : State2 n :=
  ((paritySpinor s.1.1, paritySpinor s.1.2), (parityLinks s.2.1, parityLinks s.2.2))

omit [∀ a, NeZero (n a)] in
def axisTurn (s : State2 n) : State2 n := ((-s.1.1, s.1.2),s.2)

def parityAxis (s : State2 n) : State2 n := axisTurn (spatial s)

def halfAxis (i : Fin 3) (s : State2 n) : State2 n := axisTurn (trans (half n i) s)

theorem parityAxis_twice (s : State2 n) : parityAxis (parityAxis s) = s := by
  have hp (D : DiracField n) : paritySpinor (paritySpinor D) = D := by
    funext x
    simp [paritySpinor, paritySite_involutive]
  have hn (D : DiracField n) : paritySpinor (-D) = -paritySpinor D := rfl
  simp only [parityAxis, axisTurn, spatial, hn, hp, neg_neg, parityLinks_twice]

theorem half_trans_twice (i : Fin 3) (he : Even (n i)) (s : State2 n) :
    trans (half n i) (trans (half n i) s) = s := by
  have hd (D : DiracField n) : shiftSpin (half n i) (shiftSpin (half n i) D) = D := by
    funext x
    simp only [shiftSpin, (half_action i he x).2]
  have ha (A : LinkArray n) : shiftLinks (half n i) (shiftLinks (half n i) A) = A := by
    funext a x
    simp only [shiftLinks, (half_action i he x).2]
  simp only [trans, hd, ha]

theorem halfAxis_twice (i : Fin 3) (he : Even (n i)) (s : State2 n) :
    halfAxis i (halfAxis i s) = s := by
  have ht (z : State2 n) : trans (half n i) (axisTurn z) = axisTurn (trans (half n i) z) :=
    rfl
  rw [halfAxis, halfAxis, ht, half_trans_twice i he]
  simp [axisTurn]

variable {m r q : ℝ} {z : ℝ → State2 n}

theorem TwoFlow.translated (h : TwoFlow m r q z) (d : Sites n) :
    TwoFlow m r q (fun t => trans d (z t)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t x
    simp only [trans, shift_H]
    exact h.1 t (x + d)
  · intro t x
    simp only [trans, shift_H]
    exact h.2.1 t (x + d)
  · exact fun t a x => h.2.2.1 t a (x + d)
  · intro t a x
    simp only [trans, magnetic_shift, twoSpeciesCurrent, shift_current]
    exact h.2.2.2 t a (x + d)

theorem TwoFlow.inverted (h : TwoFlow m r q z) :
    TwoFlow m r q (fun t => spatial (z t)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t x
    simp only [spatial, diracWilsonH_parity_covariant]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.1 t (paritySite x)
    exact ⟨h₃,h₄,h₁,h₂⟩
  · intro t x
    simp only [spatial, diracWilsonH_parity_covariant]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2.1 t (paritySite x)
    exact ⟨h₃,h₄,h₁,h₂⟩
  · exact fun t a x => (h.2.2.1 t a (mirror a x)).neg
  · intro t a x
    refine (h.2.2.2 t a (mirror a x)).neg.congr_deriv ?_
    simp only [spatial, magnetic_parity_covariant, twoSpeciesCurrent,
      diracWilsonCurrent_parity_covariant, parityLinks, mirror]
    ring

theorem TwoFlow.turned (h : TwoFlow m r q z) :
    TwoFlow m r q (fun t => axisTurn (z t)) := by
  refine ⟨?_,h.2.1,h.2.2.1,?_⟩
  · intro t x
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.1 t x
    simp only [axisTurn, spin_neg_H, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, mul_neg]
    exact ⟨h₁.neg, h₂.neg, h₃.neg, h₄.neg⟩
  · intro t a x
    simp only [axisTurn, twoSpeciesCurrent, spin_neg_current]
    exact h.2.2.2 t a x

theorem TwoFlow.parity (h : TwoFlow m r q z) :
    TwoFlow m r q (fun t => parityAxis (z t)) := h.inverted.turned

theorem TwoFlow.halfTurn (h : TwoFlow m r q z) (i : Fin 3) :
    TwoFlow m r q (fun t => halfAxis i (z t)) := (h.translated (half n i)).turned

/-- Przeniesienie punktu stałego z chwili 0 nie wymaga dodatkowego warunku
na prądy w późniejszych chwilach. -/
theorem TwoFlow.propagate (h : TwoFlow m r q z) {σ : State2 n → State2 n}
    (hσ : TwoFlow m r q (fun t => σ (z t))) (h₀ : σ (z 0) = z 0) : ∀ t, σ (z t) = z t := by
  have huniq := twoSpecies_global_well_posed m r q (z 0).1.1 (z 0).1.2 (z 0).2.1 (z 0).2.2
  exact congrFun (huniq.unique (y₁ := fun t => σ (z t)) (y₂ := z) ⟨h₀,hσ⟩ ⟨rfl,h⟩)

end SeedCore.V5.CPTest
