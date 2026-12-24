import SeedCore.L0_Abstract
import SeedCore.L0_SpinorLorentz
import SeedCore.L3_LatticeHodge
import SeedCore.L3_LatticeNonAbelian
import SeedCore.L3_SL2CGravity
import SeedCore.L4_DiracWilsonMaxwell
import SeedCore.L4_DiracWilsonConservation
import SeedCore.L4_DiracWilsonWellPosed
import SeedCore.L4_ClockDiracWilson
import SeedCore.L5_DiracMaxwellPhysics
import SeedCore.L5_DiracMaxwellTwoSpecies
import SeedCore.L5_DiscreteIntegrator
import SeedCore.L5_SU3YangMillsDynamics
import SeedCore.L5_DiscreteConsistency
import SeedCore.L5_CoulombAndGreen
import SeedCore.L5_SpinMagneticAndNoether
import SeedCore.L5_SeedLorentzLinks
import SeedCore.L5_BlochHiggsJackiwRebbi
import SeedCore.L5_MonopoleChargeBianchi
import SeedCore.L5_GeorgiGlashowSpectrum
import SeedCore.L5_MonopoleBianchiBridge
import SeedCore.L5_WilsonLoopsAndConfinementBase
import SeedCore.L5_THooftProjectionAndDirac1D
import SeedCore.L5_Euclidean4DWilsonMC
import SeedCore.L5_THooftProjectorAndResidualU1
import SeedCore.L5_JR3DSymmetriesAnd4DBeta
import SeedCore.L5_BargmannPhaseAndBlochFiber
import SeedCore.L5_SUNConfinementAndOpticalMetric
import SeedCore.L5_BargmannChargeAndTwistedJR
import SeedCore.L5_WeakFieldOpticsIntegrals
import SeedCore.L5_BargmannCounterexampleAndOpticsLink
import SeedCore.L5_OpticalMaxwellLattice
import SeedCore.L5_DiscreteOpticalInvariants
import SeedCore.L5_OpticalStabilityAndRemainder
import SeedCore.L5_SharpCFLAndFermatRay
import SeedCore.L5_CFLInstabilityAndNonlinearFermat
import SeedCore.L5_UnifiedEYMHPlebanski
import SeedCore.L5_BPSIntegralAndRNAsymptotics
import SeedCore.L5_CurvedJRAndLandauG2
import SeedCore.L5_LandauAbsAndHellmannFeynman
import SeedCore.L5_SpinorLLLAndChiralHF
import SeedCore.L5_SolitonNoGo
import SeedCore.L6_UnifiedGates
import SeedCore.L7_SeedUniverse
import SeedCore.L0_SU2Characterization
import SeedCore.L6_UnifiedGatesV2
import SeedCore.L7_OneFlowTrajectory
import SeedCore.L4_DiracKramersAndWilsonSelection
import SeedCore.L5_HiggsSelectionAndDerrickScale
import SeedCore.L5_DiracQuantizationAndColorCenter
import SeedCore.L0_RayActionAndPhaseSymmetry
import SeedCore.L1_GeometricExtremaToClock
import SeedCore.L2_DirectionHistoryMemory
import SeedCore.L5_TransverseMaxwellAndOpticsImpact
import SeedCore.L5_FockSphereAndMadelungBounds
import SeedCore.L0_HilbertExchangeAndFlavorBounds
import SeedCore.L1_AxisSamplingAndDimension
import SeedCore.L2_OddAxisObstructionAndSheets
import SeedCore.L3_BondTransferAndWeightedLaplacian
import SeedCore.L5_BargmannTriangleAndKoideNoGo
import SeedCore.L1_PhaseSplitAndPeriodSignature
import SeedCore.L2_HistoryCoding240
import SeedCore.L2_OptimalPackingAndTetraReadout
import SeedCore.L3_GraphPhaseReductionAndFaceSigns
import SeedCore.L5_LinearChargeProbeAndDipoleBounds
import SeedCore.L3_R63Hodge
import SeedCore.L5_R63Optical
import SeedCore.L5_HopfEmbedding
import SeedCore.L5_JRChiralReduction
import SeedCore.L5_JRCurrent
import SeedCore.L5_EmbeddedJRMaxwell
import SeedCore.L5_SeedSelectionHypotheses

/-!
# Fala 32 · Architektura sektorów i ich ścisłe powiązania

Ta warstwa łączy 65 modułów dotychczasowego rdzenia i siedem nowych
modułów. Pokrycie wraz z adapterem zgodności podlega kontroli zewnętrznej.

`OneFlow` wchodzi na drugą linię ramy Higgsa (+q), przy zerowej Yukawie.
Dynamika dubletu dla dowolnej Yukawy pozostaje ograniczona do stałego Higgsa
i abelowego pola. Równania nie identyfikują wszystkich sektorów ze sobą.
Świadkowie selekcji i kontrprzykłady nie zamykają żadnej z otwartych bramek.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L7_UnifiedArchitecture

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory

open SeedCore.L3_LatticeHodge SeedCore.L3_BondTransferAndWeightedLaplacian
open SeedCore.L5_OpticalMaxwellLattice SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_DiracMaxwellTwoSpecies SeedCore.L7_SeedUniverse

open SeedCore.L3_R63Hodge
open SeedCore.L5_R63Optical
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_SeedSelectionHypotheses

section Bridge
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

/-- Osadzenie przy tym samym czasie, tle i wszystkich prawach `OneFlow`. -/
theorem oneFlow_restricted (hu : normSq u = 1) (m r q : ℝ)
    (b : ScalarField n) (s₀ : State n) (s : ℝ → State n) :
    OneFlow m r q b s₀ s ↔
      restrictedFlow u m r q b (liftState u s₀) (fun t => liftState u (s t)) := by
  rw [lift_oneFlow_iff hu]
  exact ⟨fun h => ⟨h.start,h.dyn,h.gauss,h.norm,h.energy⟩,
    fun ⟨a,c,d,e,f⟩ => ⟨a,c,d,e,f⟩⟩

theorem unique_lifted (hu : normSq u = 1) (m r q : ℝ)
    (b : ScalarField n) (s₀ : State n) (h : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, restrictedFlow u m r q b (liftState u s₀)
      (fun t => liftState u (s t)) := by
  simp_rw [← oneFlow_restricted hu]
  exact one_flow m r q b s₀ h

/-- Przeniesienie konkretnego startu z 31B dla każdego boku długości co najmniej trzy.
To twierdzenie o każdej z osobna wybranej siatce. -/
theorem lifted_variantB (hu : normSq u = 1) (N : ℕ) (hN : N + 1 ≥ 3) :
    ∃! s : ℝ → State (uniformDims N),
      restrictedFlow u (meshH N) 1 1 (fun _ => 2 * meshH N ^ 3)
        (liftState u (sampledInitPsi N, sampledInitA N, sampledInitEB N))
        (fun t => liftState u (s t)) := by
  simp_rw [← oneFlow_restricted hu]
  exact one_flow_variantB N hN

/-- Przy wyborze Wilsona r > 0 wyjątek m = r = 0 odpada. -/
theorem selected_real_split (S : SeedSelectionHypotheses) (hu : normSq u = 1) (m gY : ℝ) :
    (∀ (d : Fin 3 → ℕ) [∀ i, NeZero (d i)] (A : LinkArray d),
      realSplitAt u m S.r gY S.q A) ↔ gY = 0 := by
  rw [real_split_all_grids_iff hu]
  simp [S.r_pos.ne']

/-- Dwa testy przy potencjale zerowym wystarczają po selekcji Wilsona.
Na jednym węźle wykrywamy m·gY, na dwóch pozostaje test r·gY dla m = 0. -/
theorem selected_two_grids_iff (S : SeedSelectionHypotheses) (hu : normSq u = 1)
    (m gY : ℝ) :
    realSplitAt u m S.r gY S.q (0 : LinkArray oneSite) ∧
    realSplitAt u m S.r gY S.q (0 : LinkArray twoSites) ↔ gY = 0 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    by_contra hg
    have hz (a : Fin 3) (x : Sites oneSite) :
        gridLink S.q 0 a x = ((1 : ℝ) : ℂ) := by
      rw [SeedCore.L4_DiracWilsonConservation.gridLink_zero, Complex.ofReal_one]
    have hm : m = 0 := by
      simpa using (mul_eq_zero.mp (realSplitAt_forces hu hz h₁)).resolve_right hg
    subst m
    exact S.r_pos.ne' ((twoSites_forces hu h₂).resolve_right hg)
  · intro hg
    have hs := (selected_real_split S hu m gY).mpr hg
    exact ⟨hs oneSite 0, hs twoSites 0⟩

end Bridge

/-- Mosty działające na jednym torusie, bez przenoszenia wniosków o znaku
wag z operatora skalarnego na trójwymiarowy operator na łączach. -/
structure SectorLinks (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop where
  core : SeedUniverse n
  hodge : ∀ p : ScalarField n, LcW (siteWeights 1) p = lap p
  optical : ∀ (np : PlaqWeight n) (A : LinkArray n),
    LcW (opticalWeights np) (onLinks A) = onLinks (opticalCurlB np A)
  nonnegative : ∀ np : PlaqWeight n, (∀ a b x, 0 < np a b x) →
    ((∃ c : LinkVertex n → LinkVertex n → ℝ, (∀ i j, 0 ≤ c i j) ∧
      ∀ A : LinkArray n, graphForm c (onLinks A) (onLinks A) =
        dotLinks A (opticalCurlB np A)) ↔ ∀ a b, 1 < n a → 1 < n b → a = b)
  coupled : ∀ {u : SeedPair} (hu : normSq u = 1) (m r gY q : ℝ) (A : LinkArray n),
    (fieldEquiv hu).symm ∘ jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) ∘
      fieldEquiv hu =
      Prod.map (chiralDW m r gY (-q) A) (chiralDW m r (-gY) q A)
  lift : ∀ {u : SeedPair}, normSq u = 1 → ∀ (m r q : ℝ) (b : ScalarField n) (s₀ : State n),
    gaussDW q b s₀.1 s₀.2.2 = 0 → ∃! s : ℝ → State n,
      restrictedFlow u m r q b (liftState u s₀) (fun t => liftState u (s t))
  poisson : ∀ {w : LinkArray n}, (∀ a x, 0 < w a x) → ∀ f : ScalarField n,
    (∃! p : ScalarField n, (∑ x, p x) = 0 ∧ LcW (siteWeights w) p = f) ↔ (∑ x, f x) = 0
  currents : ∀ {u : SeedPair}, normSq u = 1 → ∀ (r q : ℝ) (A : LinkArray n) (P D : DiracField n),
    jrChargeCurrent u r q (embed u q A) (join u P D) =
      (-q) • diracWilsonCurrent r (-q) A P + q • diracWilsonCurrent r q A D
  noZero : ∀ {u : SeedPair}, normSq u = 1 → ∀ (m r gY q : ℝ), gY ≠ 0 →
    ∀ (A : LinkArray n) {Ψ : DoubletField n},
      jrDiracH m r gY (embed u q A) (fun _ => blochHiggs u) Ψ = 0 → Ψ = 0
  evolution : ∀ {u : SeedPair}, normSq u = 1 → ∀ (m r gY q : ℝ) (s₀ : JRState n),
    ∃! s : ℝ → JRState n, s 0 = s₀ ∧ embeddedJRMaxwell u m r gY q
      (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2)

theorem all_tori (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : SectorLinks n where
  core := canonicalSeedUniverse
  hodge := LcW_one_eq_lap
  optical := LcW_opticalWeights
  nonnegative _ := positive_medium_nonneg_iff
  coupled := jrDiracH_conjugacy
  lift := unique_lifted
  poisson := weighted_poisson_iff
  currents := jrCharge_join
  noZero := jrDiracH_no_zero_mode
  evolution := embeddedJRMaxwell_global

/-- Zestaw twierdzeń dla zamkniętego rdzenia oraz jawnie wskazanych sektorów.
Każdy wybór parametrów występuje pod własnym kwantyfikatorem. -/
structure UnifiedArchitecture : Prop where
  inherited : ClosedCoreGates
  sectors : ∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)], SectorLinks n
  selection : ∀ S : SeedSelectionHypotheses, SeedSelectionConsequences S
  distinct : ∃ S T : SeedSelectionHypotheses, S ≠ T ∧
    SeedSelectionConsequences S ∧ SeedSelectionConsequences T
  split : ∀ S : SeedSelectionHypotheses, ∀ {u : SeedPair}, normSq u = 1 → ∀ m gY : ℝ,
    (∀ (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (A : LinkArray n),
      realSplitAt u m S.r gY S.q A) ↔ gY = 0
  opticalObstruction : ¬ ∃ c : LinkVertex demoDims → LinkVertex demoDims → ℝ,
    (∀ i j, 0 ≤ c i j) ∧ ∀ A : LinkArray demoDims, graphForm c (onLinks A) (onLinks A) =
      dotLinks A (opticalCurlB demoNp A)
  twoGrids : ∀ S : SeedSelectionHypotheses, ∀ {u : SeedPair}, normSq u = 1 → ∀ m gY : ℝ,
    realSplitAt u m S.r gY S.q (0 : LinkArray oneSite) ∧
    realSplitAt u m S.r gY S.q (0 : LinkArray twoSites) ↔ gY = 0

/-- Świadek architektury. Nie zakłada wspólnej dynamiki wszystkich sektorów
ani żadnego rozwiązania problemów otwartych. -/
theorem unified : UnifiedArchitecture where
  inherited := closedCoreGates_witness
  sectors := all_tori
  selection := selection_consequences
  distinct := simultaneous_witnesses
  split S := selected_real_split S
  opticalObstruction := demo_no_nonnegative_graph
  twoGrids S := selected_two_grids_iff S

/-! ## Audyt zależności -/

#print axioms oneFlow_restricted
#print axioms unique_lifted
#print axioms lifted_variantB
#print axioms selected_real_split
#print axioms selected_two_grids_iff
#print axioms SectorLinks
#print axioms all_tori
#print axioms UnifiedArchitecture
#print axioms unified

end SeedCore.L7_UnifiedArchitecture
