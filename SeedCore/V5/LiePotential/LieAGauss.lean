import SeedCore.V5.LiePotential.LieAReduction
import SeedCore.V5.YangMills.B1RestrictWard

/-!
# Resztkowe cechowanie i prawo Gaussa na osi

Na rzeczywistych potencjałach parametrem jest funkcja rzeczywista h.
Na łączach działa jej obraz w stabilizatorze U(1). Te dwa opisy
rozróżniamy, gdyż przesunięcie o gradient pełnych okresów nadal zmienia A.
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
open SeedCore.V5.B1Restrict (hamiltonPath currentAligned scalarBalanced constraintAt
  constraint_propagates)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

def Reduced (c : Couplings) (u : SeedPair) (q : ℝ) (s : ℝ → JRState n) : Prop :=
  embeddedJRMaxwell u c.m c.r c.gY q (fun t => (s t).1)
    (fun t => (s t).2.1) (fun t => (s t).2.2)

theorem reduced_global (hu : normSq u = 1) (c : Couplings) (q : ℝ) (y : JRState n) :
    ∃! s : ℝ → JRState n, s 0 = y ∧ Reduced c u q s :=
  embeddedJRMaxwell_global hu c.m c.r c.gY q y

theorem axis_variation_global (hu : normSq u = 1) (c : Couplings) (q : ℝ) (y : JRState n) :
    ∃! s : ℝ → JRState n, s 0 = y ∧ hamiltonPath (axisEnergy c u q)
      (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  simp only [hamilton_axis_iff hu]
  exact reduced_global hu c q y

def axisGauge (u : SeedPair) (q : ℝ) (h : Sites n → ℝ) (y : JRState n) : JRState n :=
  (fun x => isoActSpinor (SeedCore.L5_HopfEmbedding.residual u q h x) (y.1 x), gaugeLinks h y.2.1, y.2.2)

theorem gauge_zero (u : SeedPair) (q : ℝ) (y : JRState n) : axisGauge u q 0 y = y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext x
    simp [axisGauge, SeedCore.L5_HopfEmbedding.residual, hopfRot, actSpinor_one]
  · funext a x
    simp [axisGauge, gaugeLinks]

theorem gauge_add (hu : normSq u = 1) (q : ℝ) (g h : Sites n → ℝ) (y : JRState n) :
    axisGauge u q g (axisGauge u q h y) = axisGauge u q (g+h) y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext x
    simp only [axisGauge, SeedCore.L5_HopfEmbedding.residual, ← actSpinor_mul, hopf_add hu, Pi.add_apply,
      mul_add, neg_add]
  · funext a x
    simp only [axisGauge, gaugeLinks, Pi.add_apply]
    ring

theorem axisGauge_links (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ) (y : JRState n) :
    links q (axisLift u (axisGauge u q h y)).1.1.1 =
      nonAbelianGaugeTransform (SeedCore.L5_HopfEmbedding.residual u q h) (links q (axisLift u y).1.1.1) := by
  change links q (paint u (gaugeLinks h y.2.1)) =
    nonAbelianGaugeTransform (SeedCore.L5_HopfEmbedding.residual u q h) (links q (paint u y.2.1))
  rw [links_paint hu, links_paint hu, embed_gauge hu]

theorem energy_axisGauge (hu : normSq u = 1) (c : Couplings) (q : ℝ) (h : Sites n → ℝ)
    (y : JRState n) :
    energy c q (axisLift u (axisGauge u q h y)) = energy c q (axisLift u y) := by
  change axisEnergy c u q (axisGauge u q h y).1 (axisGauge u q h y).2.1 (axisGauge u q h y).2.2 =
    axisEnergy c u q y.1 y.2.1 y.2.2
  rw [axisEnergy_eq hu, axisEnergy_eq hu]
  exact congrArg (quartic (n := n) c (seedField u) + ·)
    (jrCoupledEnergy_gauge hu c.m c.r c.gY q h y.1 y.2.1 y.2.2)

theorem charge_axisGauge (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ)
    (y : JRState n) (x : Sites n) :
    jrChargeDensity u q ((axisGauge u q h y).1 x) = jrChargeDensity u q (y.1 x) := by
  obtain ⟨hg,hs⟩ := residual_stabilizes hu q h x
  have hU := adjoint_unitary hg
  have e := trPair_conjugate hU (charge (y.1 x)).val (blochHiggs u)
  rw [hs] at e
  rw [axisGauge, ← charge_seed, ← charge_seed, charge_gauge hU]
  exact congrArg (q * ·) e

theorem gauss_axisGauge (hu : normSq u = 1) (q : ℝ) (b h : Sites n → ℝ) (y : JRState n) :
    jrGauss u q b (axisGauge u q h y) = jrGauss u q b y := by
  funext x
  rw [jrGauss, charge_axisGauge hu]
  rfl

theorem Reduced.gauge {c : Couplings} {q : ℝ} {s : ℝ → JRState n}
    (hd : Reduced c u q s) (hu : normSq u = 1) (h : Sites n → ℝ) :
    Reduced c u q (fun t => axisGauge u q h (s t)) :=
  embeddedJRMaxwell_gauge hu hd h

theorem Reduced.gauss {c : Couplings} {q : ℝ} {s : ℝ → JRState n}
    (hd : Reduced c u q s) (hu : normSq u = 1) (b : Sites n → ℝ) (t v : ℝ) :
    jrGauss u q b (s t) = jrGauss u q b (s v) :=
  jrGauss_conserved hu hd b t v

/-- Jawny funkcjonał na stanie liniowym. Zachowanie poniżej wymaga
pozostawania na osi i nie jest deklaracją lokalnej symetrii całego SU(2). -/
def axisGauss (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (z : Space n) : Sites n → ℝ :=
  jrGauss u q b (readAxis u z)

theorem axisGauss_lift (hu : normSq u = 1) (q : ℝ) (b : Sites n → ℝ) (y : JRState n) :
    axisGauss u q b (axisLift u y) = jrGauss u q b y := by
  rw [axisGauss, readAxis_lift hu]

theorem Dynamics.readAxis_reduced {c : Couplings} {q : ℝ} {z : ℝ → Space n}
    (hd : Dynamics c q z) (hu : normSq u = 1)
    (ha : ∀ t, z t ∈ Set.range (axisLift u)) :
    Reduced c u q (fun t => readAxis u (z t)) := by
  have he (t : ℝ) : axisLift u (readAxis u (z t)) = z t := by
    obtain ⟨y,hy⟩ := ha t
    rw [← hy, readAxis_lift hu]
  have h : Dynamics c q (fun t => axisLift u (readAxis u (z t))) := by
    rw [funext he]
    exact hd
  exact ((dynamics_axis_iff hu c q (fun t => (readAxis u (z t)).1)
    (fun t => (readAxis u (z t)).2.1) (fun t => (readAxis u (z t)).2.2)).mp h).1

theorem Dynamics.axisGauss_eq {c : Couplings} {q : ℝ} {z : ℝ → Space n}
    (hd : Dynamics c q z) (hu : normSq u = 1)
    (ha : ∀ t, z t ∈ Set.range (axisLift u)) (b : Sites n → ℝ) (t v : ℝ) :
    axisGauss u q b (z t) = axisGauss u q b (z v) :=
  (hd.readAxis_reduced hu ha).gauss hu b t v

/-- Dodatkowo: wszystkie trzy testy Gaussa z 36A są zachowane na
podniesieniu z pełnym wyrównaniem prądu i bilansem pola skalarnego. -/
theorem lift_with_constraints (hu : normSq u = 1) {c : Couplings} {q : ℝ}
    {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}
    (hd : embeddedJRMaxwell u c.m c.r c.gY q Ψ A E)
    (hj : ∀ t, currentAligned u c.r (embed u q (A t)) (Ψ t))
    (hs : ∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t))
    (b : Sites n → ℝ) (h₀ : constraintAt u q b Ψ A E 0) :
    Dynamics c q (fun t => axisState u (Ψ t) (A t) (E t)) ∧
      ∀ t, constraintAt u q b Ψ A E t :=
  ⟨lift_maxwell hu hd hj hs, constraint_propagates hu hd.1 hj hs
    (Z := fun t => magnetic (A t)) (fun t => divergence_magnetic (A t)) hd.2.2 b h₀⟩

end SeedCore.V5.LieA
