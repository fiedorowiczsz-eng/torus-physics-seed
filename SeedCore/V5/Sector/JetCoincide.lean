import SeedCore.V5.Sector.JetReadout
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

variable {r : ℝ → RadialState n}

/-- Same joined history, physical Gauss with zero background in 36A,
unit radius in III and no change of the lifted Maxwell variables. -/
def Coincide (u : SeedPair) (q : ℝ) (W : (ℝ → Phase n) → Prop) (r : ℝ → RadialState n) :=
  UnitRadius r ∧ W (oldState u q ∘ r) ∧ ∀ t x, G q (oldState u q (r t)) x = 0

def AllTests (c : Couplings) (u : SeedPair) (q : ℝ) (r : ℝ → RadialState n) :=
  UnitRadius r ∧ jrGauss u q 0 (emitted u (r 0)) = 0 ∧
  ∀ t, Measured c .chiral q u (r t)

def WForce (c : Couplings) (q : ℝ) (u : SeedPair) (r : ℝ → RadialState n) :=
  ∀ t, currentAligned u c.r (embed u q (r t).2.1.1) (emitted u (r t)).1

def WScalar (c : Couplings) (u : SeedPair) (r : ℝ → RadialState n) :=
  ∀ t, scalarBalanced u c.lam c.v c.gY (emitted u (r t)).1

theorem transfer_iff (hu : normSq u = 1) (hq : q ≠ 0) (hr : Solves c .chiral q r)
    {W : (ℝ → Phase n) → Prop} {C : Prop}
    (hw : Emission c u q r →
      (W (oldState u q ∘ r) ↔ C ∧ WForce c q u r ∧ WScalar c u r)) :
    Coincide u q W r ↔ AllTests c u q r ∧ C := by
  constructor
  · rintro ⟨hf,h,hg⟩
    obtain ⟨hc,hj,hs⟩ := (hw (em_static hu hr hf)).mp h
    have H (t : ℝ) := (zero_old_iff hu hq (r t)).mp (hg t)
    exact ⟨⟨hf,(H 0).1,fun t => ⟨hj t,(H t).2,hs t⟩⟩,hc⟩
  · rintro ⟨⟨hf,hg,hm⟩,hc⟩
    exact ⟨hf,(hw (em_static hu hr hf)).mpr ⟨hc,fun t => (hm t).1,fun t => (hm t).2.2⟩,
      fun t => (zero_old_iff hu hq _).mpr
        ⟨(readout_propagation hu hr t).mpr hg,(hm t).2.1⟩⟩

def EveryFaceZero (r : ℝ → RadialState n) : Prop :=
  ∀ t, SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (r t).2.1.1 = 0

theorem transfer_wilson (hu : normSq u = 1) (hq : q ≠ 0) (hr : Solves c .chiral q r) :
    Coincide u q (B1Bridge.motion c q) r ↔ AllTests c u q r ∧ EveryFaceZero r := by
  apply transfer_iff hu hq hr
  intro he
  exact B1Bridge.simultaneous (c := c) hu hq he

theorem transfer_cap (hu : normSq u = 1) (hq : q ≠ 0) (hr : Solves c .chiral q r) :
    Coincide u q (B1General.motion c (capEnergy q) q) r ↔
      AllTests c u q r ∧ (∀ t, halfBranch q (r t).2.1.1) := by
  apply transfer_iff hu hq hr
  intro he
  exact B1Restrict.cap_lift_iff (lam := c.lam) (v := c.v) hu hq he

theorem transfer_cap_small (hu : normSq u = 1) (hq : q ≠ 0) (hr : Solves c .chiral q r)
    (hs : capSmall u c.m c.r c.gY q (emitted u (r 0))) :
    Coincide u q (B1General.motion c (capEnergy q) q) r ↔ AllTests c u q r := by
  rw [transfer_cap hu hq hr]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro t
  have he := em_static hu hr h.1
  have ho : B1Restrict.openBranch (2*q) (r t).2.1.1 :=
    B1Restrict.capSmall_open hs (jrEM_uniform_bound hu he t)
  exact (B1Restrict.halfBranch_iff q _).mpr (B1Restrict.closed_of_open ho)

end SeedCore.V5.Polynomial
