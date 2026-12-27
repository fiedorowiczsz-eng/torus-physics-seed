import SeedCore.V5.YangMills.B1RestrictMixed
import SeedCore.V5.YangMills.B1RestrictLift
import SeedCore.V5.YangMills.B1RestrictFlat

/-!
# Kryterium w zmiennych dwóch pól Diraca

Po prawej stronie nie występują pochodne, macierze próbne ani nieznane
siły. Więzy sprawdzamy tylko w chwili zerowej. Czasowego zachowania
pozostałych warunków nie wnioskujemy z samej ich wartości początkowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {lam v m r gY q : ℝ} {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

theorem lift_and_gauss_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) (b : Sites n → ℝ) :
    (axisCanonical u lam v m r gY q Ψ A E ∧
      ∀ t, constraintAt u q b Ψ A E t) ↔
      (flux (A 0) = 0 ∧ flux (E 0) = 0 ∧
        ∀ t, flux (jrChargeCurrent u r q (embed u q (A t)) (Ψ t)) = 0) ∧
      (∀ t, currentAligned u r (embed u q (A t)) (Ψ t)) ∧
      (∀ t, scalarBalanced u lam v gY (Ψ t)) ∧ constraintAt u q b Ψ A E 0 := by
  rw [lift_iff hu hq hd, zero_flux_trajectory_iff (A := A) (E := E)
    (J := fun t => jrChargeCurrent u r q (embed u q (A t)) (Ψ t)) hd.2.1 hd.2.2]
  constructor
  · rintro ⟨⟨hf,hj,hs⟩,hg⟩
    exact ⟨hf,hj,hs,hg 0⟩
  · rintro ⟨hf,hj,hs,hg⟩
    exact ⟨⟨hf,hj,hs⟩,constraint_propagates hu hd.1 hj hs (Z := fun t => magnetic (A t))
      (fun t => divergence_magnetic (A t)) hd.2.2 b hg⟩

/-- Warunki na obu liniach z osobnym członem Warda dla źródła skalarnego
i lokalnym tłem o rzeczywistym współczynniku b. -/
theorem doublet_criterion (hu : normSq u = 1) (hq : q ≠ 0) (lam v : ℝ)
    {P D : ℝ → DiracField n}
    (hd : embeddedJRMaxwell u m r gY q (fun t => join u (P t) (D t)) A E) (b : Sites n → ℝ) :
    (axisCanonical u lam v m r gY q (fun t => join u (P t) (D t)) A E ∧
      ∀ t, constraintAt u q b (fun y => join u (P y) (D y)) A E t) ↔
      (flux (A 0) = 0 ∧ flux (E 0) = 0 ∧
        ∀ t, flux ((-q) • diracWilsonCurrent r (-q) (A t) (P t) +
          q • diracWilsonCurrent r q (A t) (D t)) = 0) ∧
      (∀ t a x, mixedCoeff r a (P t x) (D t (after a x)) =
        star (mixedCoeff r a (D t x) (P t (after a x)))) ∧
      (∀ t x, 4 * lam * (1 - v ^ 2) =
        gY * ((diracInner (D t x) (axial (D t x))).re -
          (diracInner (P t x) (axial (P t x))).re) ∧
        (gY = 0 ∨ diracInner (P t x) (axial (D t x)) = 0)) ∧
      (∀ x, divergence (E 0) x = q * (diracDensity (D 0 x) - diracDensity (P 0 x) - b x)) ∧
      ∀ x, diracInner (P 0 x) (D 0 x) = 0 := by
  rw [lift_and_gauss_iff hu hq hd]
  simp only [jrCharge_join hu, currentAligned_iff hu, scalarBalanced_iff hu, constraintAt,
    gauss_components hu hq]

end SeedCore.V5.B1Restrict
