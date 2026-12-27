import SeedCore.V5.Witness.UniSignsLaunch
import SeedCore.V5.Witness.SlabBoundFaces
import SeedCore.V5.Witness.PairNBridge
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

namespace SeedCore.V5.SignLock

open SeedCore.V5.Product SeedCore.V5.Product.Flavour SeedCore.V5.SpinU SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (axis currentAligned densityAligned scalarBalanced)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}

open SeedCore.V5
open SeedCore.V5.B1Restrict (halfBranch capEnergy capMagnetic capEnergy_iff capMagnetic_iff cap_lift_iff)
open SeedCore.V5.B1Bridge (axisPath G)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open Filter hiding join pi
open Topology
open Real (pi)

variable {h : Even (n 0)} {v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n} {u : SeedPair}

def old (u : SeedPair) (q : ℝ) (z : ℝ → Duo n) :=
  axisPath u q (take u ∘ z) (fun t => (z t).1.2.1) (fun t => (z t).2.2)

structure Capped (u : SeedPair) (q : ℝ) (c : Couplings) (z : ℝ → Duo n) : Prop where
  branch : ∀ t, halfBranch q (z t).1.2.1
  energy : ∀ t, capEnergy q (embed u q (z t).1.2.1) = emEnergy (z t).1.2.1 0
  force : ∀ t, capMagnetic q (z t).1.2.1 = magnetic (z t).1.2.1
  gauss : ∀ t x, G q (old u q z t) x = 0
  full : B1General.motion c (capEnergy q) q (old u q z)
  unique : ∀ f : ℝ → Phase n, f 0 = old u q z 0 → B1General.motion c (capEnergy q) q f →
    f = old u q z

theorem Exact.branch (hz : Exact h (PairN.params lam scale hl) b q v z)
    (hv : lam = 0 ∨ scale^2 = 1) (hs : 4*q^2 * (v^2/2 + 2) ≤ pi^2) :
    ∀ t, halfBranch q (z t).1.2.1 :=
  Slab.inside (c := PairN.params lam scale hl) rfl rfl rfl hv hz.full.toLaunch hs

theorem Exact.cap (hz : Exact h (PairN.params lam scale hl) b q v z)
    (hu : normSq u = 1) (hq : q ≠ 0) (hv : lam = 0 ∨ scale^2 = 1)
    (hs : 4*q^2 * (v^2/2 + 2) ≤ pi^2) :
    Capped u q (PairN.params lam scale hl) z := by
  have hb := hz.branch hv hs
  have he : embeddedJRMaxwell u 0 0 0 q (PairN.paired u (readP ∘ z) (readD ∘ z))
      (fun t => (z t).1.2.1) (fun t => (z t).2.2) := hz.maxwell u hu
  have hi := (hz.stays 0).split
  refine ⟨hb,fun t => (capEnergy_iff hu hq _).mpr (hb t),
    fun t => (capMagnetic_iff hq _).mpr (hb t),
    PairN.matrix_gauss hu he hi (hz.gauss u hu 0),?_,?_⟩
  · exact (cap_lift_iff (lam := lam) (v := scale) hu hq he).mpr
      ⟨hb,fun t => ((hz.stays t).observed u hu).1,fun t => ((hz.stays t).observed u hu).2.2⟩
  · intro f hf hw
    exact (PairN.cap_match_iff hu hq hv he hi hw hf).mpr hb

theorem Exact.wilson_fails (hz : Exact h (PairN.params lam scale hl) b q v z)
    (hu : normSq u = 1) (hq : q ≠ 0) (hn : ∃ t, signal (z t) ≠ 0) :
    ¬ B1Bridge.motion (PairN.params lam scale hl) q (old u q z) := by
  obtain ⟨t,ht⟩ := hn
  have he : embeddedJRMaxwell u 0 0 0 q (PairN.paired u (readP ∘ z) (readD ∘ z))
      (fun t => (z t).1.2.1) (fun t => (z t).2.2) := hz.maxwell u hu
  apply PairN.wilson_impossible hu hq hl scale he
  exact ⟨t,fun hf => ht (congrFun (congrFun (congrFun hf 2) 0) 0)⟩

end SeedCore.V5.SignLock
