import SeedCore.V5.YangMills.B1RestrictHamilton

/-!
# Port OneFlow bez importu wyższych warstw

Prawa strona jest koniunkcją dokładnie pięciu pól struktury OneFlow
w kolejności definicji. Używamy oryginalnego liftState i zachowujemy tło b.
W osadzeniu +q zajmuje drugą linię, przy gY = 0.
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

open SeedCore.L4_DiracWilsonWellPosed (diracMaxwell_global_well_posed)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

/-- Start, równania i niezmienniki pojedynczego rozwiązania. -/
def oneFlowFields (m r q : ℝ) (b : Sites n → ℝ) (s₀ : State n)
    (s : ℝ → State n) : Prop :=
  s 0 = s₀ ∧ DiracMaxwellDynamics m r q
    (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) ∧
  (∀ t, gaussDW q b (s t).1 (s t).2.2 = 0) ∧
  (∀ t, (∑ x, diracDensity ((s t).1 x)) = ∑ x, diracDensity (s₀.1 x)) ∧
  (∀ t, totalEnergy m r q (s t).1 (s t).2.1 (s t).2.2 =
    totalEnergy m r q s₀.1 s₀.2.1 s₀.2.2)

/-- Warunki na nieograniczonym dublecie wraz z rzeczywistymi A,E.
Energia i prawo ruchu odpowiadają tej samej wariacji. -/
def coverFlow (u : SeedPair) (m r gY q : ℝ) (b : Sites n → ℝ) (y₀ : JRState n)
    (y : ℝ → JRState n) : Prop :=
  y 0 = y₀ ∧ hamiltonPath (coverEnergy u m r gY q)
    (fun t => (y t).1) (fun t => (y t).2.1) (fun t => (y t).2.2) ∧
  (∀ t, jrGauss u q b (y t) = 0) ∧
  (∀ t, jrTotalNorm (y t) = jrTotalNorm y₀) ∧
  (∀ t, coverEnergy u m r gY q (y t).1 (y t).2.1 (y t).2.2 =
    coverEnergy u m r gY q y₀.1 y₀.2.1 y₀.2.2)

/-- Dowolny stan spełniający osiowy więz Gaussa, z obiema liniami i
dowolnym gY, ma dokładnie jedną globalną trajektorię wariacyjną. -/
theorem cover_cauchy (hu : normSq u = 1) (m r gY q : ℝ) (b : Sites n → ℝ) (y₀ : JRState n)
    (h₀ : jrGauss u q b y₀ = 0) :
    ∃! y, coverFlow u m r gY q b y₀ y := by
  obtain ⟨y,⟨hy,hd,hg,hn,_,hw⟩,_⟩ := embeddedJRMaxwell_Cauchy hu m r gY q b y₀ h₀
  refine ⟨y,⟨hy,(hamilton_cover_iff hu m r gY q _ _ _).mpr hd,hg,hn,hw⟩,?_⟩
  rintro z ⟨hz,hz',_⟩
  exact (embeddedJRMaxwell_global hu m r gY q y₀).unique
    ⟨hz,(hamilton_cover_iff hu m r gY q _ _ _).mp hz'⟩ ⟨hy,hd⟩

/-- Równoważność obustronna z warunkami OneFlow na dokładnie tej samej drodze. -/
theorem cover_oneFlow_iff (hu : normSq u = 1) (m r q : ℝ) (b : Sites n → ℝ)
    (s₀ : State n) (s : ℝ → State n) :
    coverFlow u m r 0 q b (liftState u s₀) (fun t => liftState u (s t)) ↔
      oneFlowFields m r q b s₀ s := by
  rw [coverFlow, hamilton_cover_iff hu]
  exact lift_oneFlow_iff hu m r q b s₀ s

/-- Jedyna trajektoria wśród wszystkich dubletów startujących na linii +q
jest rzeczywiście podniesieniem jednej i tylko jednej trajektorii L4. -/
theorem plus_global (hu : normSq u = 1) (m r q : ℝ) (b : Sites n → ℝ)
    (s₀ : State n) (h₀ : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, oneFlowFields m r q b s₀ s ∧
      ∀ y : ℝ → JRState n, coverFlow u m r 0 q b (liftState u s₀) y ↔
        y = fun t => liftState u (s t) := by
  obtain ⟨s,hs,hun⟩ := lifted_flow_unique hu m r q b s₀ h₀
  have hf : oneFlowFields m r q b s₀ s := (lift_oneFlow_iff hu m r q b s₀ s).mp hs
  refine ⟨s,⟨hf,fun y => ?_⟩,?_⟩
  · constructor
    · intro hy
      exact hun y hy.1 ((hamilton_cover_iff hu m r 0 q _ _ _).mp hy.2.1)
    · rintro rfl
      exact (cover_oneFlow_iff hu m r q b s₀ s).mpr hf
  · rintro z ⟨hz,_⟩
    exact (diracMaxwell_global_well_posed m r q s₀.1 s₀.2.1 s₀.2.2).unique
      ⟨hz.1,hz.2.1⟩ ⟨hf.1,hf.2.1⟩

/-- Zgodność z równaniem jednego gatunku nie wymaga założenia Gaussa,
gdy sprawdzana jest wyłącznie warstwa równań ewolucji. -/
theorem cover_plus_dynamics_iff (hu : normSq u = 1) (m r q : ℝ)
    (P : ℝ → DiracField n) (A E : ℝ → LinkArray n) :
    hamiltonPath (coverEnergy u m r 0 q) (fun t => join u 0 (P t)) A E ↔
      DiracMaxwellDynamics m r q P A E :=
  (hamilton_cover_iff hu m r 0 q _ A E).trans (embedded_single_iff hu m r q A E P)

end SeedCore.V5.B1Restrict
