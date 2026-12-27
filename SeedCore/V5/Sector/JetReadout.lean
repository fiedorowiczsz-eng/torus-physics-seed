import SeedCore.V5.Sector.JetMeasured
import SeedCore.V5.Witness.UniPairSupport
import SeedCore.V5.YangMills.B1Cap
import SeedCore.V5.YangMills.B1ChargedAxis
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
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.B1Restrict (axis mixedDefect densityAligned currentAligned
  scalarBalanced densityAligned_iff currentAligned_iff mixed_inner_re
  axis_alg axis_self inFrame_higgs offdiag_zero_iff)

open SeedCore.V5.JetFinite
open SeedCore.V5
open SeedCore.V5.B1Restrict (axisSite gauss_axis_iff capSmall capEnergy halfBranch)
open SeedCore.V5.B1Bridge (axisState axisPath G)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings} {q : ℝ}

def emitted (u : SeedPair) (s : RadialState n) : JRState n :=
  (join u s.1.1 s.1.2,s.2.1)

def oldState (u : SeedPair) (q : ℝ) (s : RadialState n) : Phase n :=
  axisState u q (emitted u s).1 s.2.1.1 s.2.1.2

def UnitRadius (r : ℝ → RadialState n) :=
  ∀ t, (r t).2.2.1 = 1 ∧ (r t).2.2.2 = 0

def Emission (c : Couplings) (u : SeedPair) (q : ℝ) (r : ℝ → RadialState n) :=
  embeddedJRMaxwell u c.m c.r c.gY q (fun t => (emitted u (r t)).1)
    (fun t => (r t).2.1.1) (fun t => (r t).2.1.2)

theorem em_static {r : ℝ → RadialState n} (hu : normSq u = 1)
    (hr : Solves c .chiral q r) (hf : UnitRadius r) : Emission c u q r := by
  have he : toWorld ∘ r = fun t =>
      frozen (r t).1.1 (r t).1.2 (r t).2.1.1 (r t).2.1.2 := by
    funext t
    rw [Function.comp_apply,toWorld,(hf t).1,(hf t).2]
    rfl
  have hm := (local_equations _ _).mpr ((lock_eom c .chiral q r).mpr hr)
  rw [he] at hm
  exact ((local_chiral_iff c q (fun t => (r t).1.1) (fun t => (r t).1.2)
    (fun t => (r t).2.1.1) (fun t => (r t).2.1.2) hu).mp hm).1

theorem zero_old_iff (hu : normSq u = 1) (hq : q ≠ 0) (s : RadialState n) :
    (∀ x, G q (oldState u q s) x = 0) ↔
      jrGauss u q 0 (emitted u s) = 0 ∧ densityAligned u (emitted u s).1 := by
  have h := gauss_axis_iff hu hq 0 (emitted u s).1 s.2.1.1 s.2.1.2
  rw [show axisSite (n := n) u 0 = 0 by funext x; simp [axisSite]] at h
  exact (B1Bridge.G_iff (q := q) (oldState u q s)
    (B1Bridge.axis_physical hu q _ _ _)).trans h

theorem gauss_readout (hu : normSq u = 1) (b : Mode) (s : RadialState n) :
    Law (quartet c b q) (toWorld s) ↔ jrGauss u q 0 (emitted u s) = 0 := by
  have h := Matched.joined_law c b q s.1.1 s.1.2 s.2.1.1 s.2.1.2 hu
  rw [toWorld,law_lock_iff]
  rw [frozen,law_lock_iff] at h
  exact h

theorem readout_propagation (hu : normSq u = 1) {r : ℝ → RadialState n}
    (hr : Solves c .chiral q r) (t : ℝ) :
    jrGauss u q 0 (emitted u (r t)) = 0 ↔ jrGauss u q 0 (emitted u (r 0)) = 0 := by
  rw [← gauss_readout (c := c) hu .chiral,← gauss_readout (c := c) hu .chiral]
  exact (radial_certificate hr (t₀ := 0) rfl).propagate t

end SeedCore.V5.Polynomial
