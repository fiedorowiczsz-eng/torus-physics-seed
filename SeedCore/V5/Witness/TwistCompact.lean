import SeedCore.V5.Witness.TwistEvolution
import SeedCore.V5.Witness.UniWitnessLimits
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

open SeedCore.V5 SeedCore.V5.B1Restrict
open SeedCore.V5.Synthesis (CapMatch comparePath)

variable {a : SeedPair} {c : Couplings} {b : Mode} {q C : ℝ} {z : ℝ → World box Four}

structure Comparison (a : SeedPair) (c : Couplings) (q : ℝ) (z : ℝ → World box Four) : Prop where
  density : ∀ t, densityAligned a (detector (z t))
  current : ∀ t, currentAligned a c.r (embed a q (z t).1.2.1) (detector (z t))
  balanced : ∀ t, scalarBalanced a c.lam c.v c.gY (detector (z t))
  gauss : ∀ t x, B1Bridge.G q (comparePath a q z t) x = 0

theorem Orbit.comparison (s : Orbit (strength q C)) (ha : normSq a = 1) (b : Mode)
    (hq : q ≠ 0) {l v : ℝ} {hl : 0 ≤ l} (hv : l = 0 ∨ v^2 = 1) :
    Comparison a (PairN.params l v hl) q (liftAt ha (PairN.params l v hl) b s) := by
  let c := PairN.params l v hl
  let z := liftAt ha c b s
  have hf (t : ℝ) : FrozenState c b q a (s.sample t) (z t) := frozen_state ha c b q rfl hv _
  have hx (t : ℝ) := aligned ha (amplitude s C t) q (s.sample t).2.1 hv
  change Comparison a c q z
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    rw [(hf t).spin]
    exact (hx t).1
  · intro t
    rw [(hf t).spin,(hf t).potential]
    exact (hx t).2.1
  · intro t
    rw [(hf t).spin]
    exact (hx t).2.2
  · intro t x
    change B1Bridge.G q (B1Bridge.axisState a q (detector (z t)) (z t).1.2.1 (z t).2.2) x = 0
    rw [(hf t).spin,(hf t).potential,(hf t).electric]
    exact s.matrix_gauss ha hq t x

theorem Comparison.cap_iff {ha : normSq a = 1} (h : Comparison a c q z)
    (hz : Evolution ha c b q C z) (hq : q ≠ 0) :
    CapMatch a q c z ↔ ∀ t, halfBranch q (z t).1.2.1 := by
  refine ⟨fun hm => hm.branch,fun hb =>
    ⟨hb,fun t => (capEnergy_iff ha hq _).mpr (hb t),
    fun t => (capMagnetic_iff hq _).mpr (hb t),h.gauss,?_,?_⟩⟩
  · exact (cap_lift_iff (lam := c.lam) (v := c.v) ha hq hz.embedded).mpr
      ⟨hb,h.current,h.balanced⟩
  · intro f hi he
    exact (B1Cap.match_full ha hq hz.embedded he hi).mpr ⟨hb,h.current,h.balanced⟩

theorem Comparison.motion_iff {ha : normSq a = 1} (h : Comparison a c q z)
    (hz : Evolution ha c b q C z) (hq : q ≠ 0) :
    B1General.motion c (capEnergy q) q (comparePath a q z) ↔ CapMatch a q c z := by
  refine ⟨fun hm => (h.cap_iff hz hq).mpr ?_, fun hm => hm.motion⟩
  exact ((cap_lift_iff (lam := c.lam) (v := c.v) ha hq hz.embedded).mp hm).1

end SeedCore.V5.Twist
