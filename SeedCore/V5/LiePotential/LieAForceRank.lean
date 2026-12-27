import SeedCore.V5.LiePotential.LieARank
import SeedCore.V5.LiePotential.LieAReduction

/-!
# Dokładny zakres testu prądu poprzecznego

W degeneracji sprawdzamy tylko te składowe, które są widoczne w zmianie
wykładnika. Dla każdej regularnej krawędzi warunek jest pełny. Nie ma
ograniczenia strumienia ścianowego.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axis currentAligned scalarBalanced jrCurrent_zero_gen)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

/-- Test 36A wymagany dokładnie na krawędziach regularnych. -/
def RegularAligned (u : SeedPair) (r q : ℝ) (Ψ : DoubletField n) (A : LinkArray n) : Prop :=
  ∀ a x, (A a x = 0 ∨ Real.sin (q * A a x) ≠ 0) →
    ∀ K, IsSu2Alg K → jrCurrent K r (embed u q A) Ψ a x =
      axis u K * jrCurrent (blochHiggs u) r (embed u q A) Ψ a x

theorem pulled_iff_regular (hu : normSq u = 1) (r q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) :
    PulledAligned u r q Ψ A ↔ q = 0 ∨ RegularAligned u r q Ψ A := by
  constructor
  · intro h
    by_cases hq : q = 0
    · exact Or.inl hq
    refine Or.inr ?_
    intro a x hs K hK
    obtain ⟨D,hD⟩ := (dexp_bijective hu hq hs).surjective (⟨K,hK⟩ : Color)
    have he := h a x D
    rw [← dexp_axis hu q (A a x) D, hD] at he
    exact he
  · rintro (rfl | h) a x D
    · simp [dexp_uncoupled, jrCurrent_zero_gen]
    by_cases hs : A a x = 0 ∨ Real.sin (q * A a x) ≠ 0
    · rw [h a x hs _ (dexp q (A a x • fromSeed u) D).property, dexp_axis hu]
    · have ha : A a x ≠ 0 := fun h₀ => hs (Or.inl h₀)
      have hz : Real.sin (q * A a x) = 0 := Classical.byContradiction fun hn => hs (Or.inr hn)
      rw [dexp_singular hu ha hz, current_scale]
      rfl

theorem dynamics_axis_regular_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) :
    Dynamics c q (fun t => axisState u (Ψ t) (A t) (E t)) ↔
      embeddedJRMaxwell u c.m c.r c.gY q Ψ A E ∧
      (∀ t, q = 0 ∨ RegularAligned u c.r q (Ψ t) (A t)) ∧
      (∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t)) := by
  rw [dynamics_axis_iff hu]
  simp only [pulled_iff_regular hu]

theorem dynamics_regular_links_iff (hu : normSq u = 1) (c : Couplings) {q : ℝ} (hq : q ≠ 0)
    (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n)
    (hr : ∀ t a x, A t a x = 0 ∨ Real.sin (q * A t a x) ≠ 0) :
    Dynamics c q (fun t => axisState u (Ψ t) (A t) (E t)) ↔
      embeddedJRMaxwell u c.m c.r c.gY q Ψ A E ∧
      (∀ t, currentAligned u c.r (embed u q (A t)) (Ψ t)) ∧
      (∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t)) := by
  have he (t : ℝ) : RegularAligned u c.r q (Ψ t) (A t) ↔
      currentAligned u c.r (embed u q (A t)) (Ψ t) :=
    ⟨fun h a x => h a x (hr t a x), fun h a x _ => h a x⟩
  rw [dynamics_axis_regular_iff hu]
  simp only [hq, false_or, he]

end SeedCore.V5.LieA
