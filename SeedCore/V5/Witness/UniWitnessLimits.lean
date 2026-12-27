import SeedCore.V5.Witness.UniWitnessOrbit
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

namespace SeedCore.V5.Synthesis

open SeedCore.V5.Product SeedCore.V5.SignLock SeedCore.V5.PullGrid SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.V5.B1Restrict (densityAligned currentAligned scalarBalanced halfBranch capEnergy capMagnetic)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding join pi
open Topology
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {u : SeedPair} (hu : normSq u = 1)
  {c : Couplings} {b : Mode} {q v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

open SeedCore.V5

variable {w : ℝ → World n Four} {hu : normSq u = 1}

theorem Realized.wilson_fails (hw : Realized hu h c b q v w) (hy : c.gY = 0)
    (hq : q ≠ 0) {t : ℝ} (hs : field (w t) ≠ 0) :
    ¬ B1Bridge.motion c q (comparePath u q w) := by
  intro he
  have hp := hw.projected
  rw [← hy] at hp
  have hf := ((B1Bridge.simultaneous (c := c) hu hq hp).mp he).1 t
  exact hs (congrFun (congrFun (congrFun hf 2) 0) 0)

theorem Realized.cap_fails (hw : Realized hu h c b q v w) (hy : c.gY = 0)
    (hq : q ≠ 0) {t : ℝ} (hs : Outside q (w t).1.2.1) :
    ¬ B1General.motion c (capEnergy q) q (comparePath u q w) := by
  intro he
  have hp := hw.projected
  rw [← hy] at hp
  have hf := ((B1Restrict.cap_lift_iff (lam := c.lam) (v := c.v) hu hq hp).mp he).1 t
  exact hs.capped_force ((B1Restrict.capMagnetic_iff hq _).mpr hf)

/-- Complete comparison of the very same projected history. -/
structure CapMatch (u : SeedPair) (q : ℝ) (c : Couplings) (w : ℝ → World n Four) : Prop where
  branch : ∀ t, halfBranch q (w t).1.2.1
  energy : ∀ t, capEnergy q (embed u q (w t).1.2.1) = emEnergy (w t).1.2.1 0
  force : ∀ t, capMagnetic q (w t).1.2.1 = magnetic (w t).1.2.1
  gauss : ∀ t x, G q (comparePath u q w t) x = 0
  motion : B1General.motion c (capEnergy q) q (comparePath u q w)
  unique : ∀ f : ℝ → Phase n, f 0 = comparePath u q w 0 → B1General.motion c (capEnergy q) q f →
    f = comparePath u q w

theorem cap_transfer (hu : normSq u = 1) (b : Mode) (hc : Capped u q c z) :
    CapMatch u q c (put hu c b q ∘ z) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,put_potential] using hc.branch
  · simpa only [Function.comp_apply,put_potential] using hc.energy
  · simpa only [Function.comp_apply,put_potential] using hc.force
  · rw [compare_put]; exact hc.gauss
  · rw [compare_put]; exact hc.full
  · rw [compare_put]; exact hc.unique

theorem cap_experiment (hu : normSq u = 1) (hm : c.m = 0) (hr : c.r = 0)
    (hy : c.gY = 0) (hv : vacuum c) (hq : q ≠ 0) (hz : ReplicatedLaunch h c b q v z)
    (hs : 4*q^2 * (v^2/2 + 2) ≤ pi^2) : CapMatch u q c (put hu c b q ∘ z) := by
  rcases c with ⟨m,r,y,l,k,hl⟩
  change m = 0 at hm
  change r = 0 at hr
  change y = 0 at hy
  subst m r y
  have he : Exact h (PairN.params l k hl) b q v z := of_replica rfl rfl rfl hv hz
  exact cap_transfer hu b (he.cap hu hq hv hs)

end SeedCore.V5.Synthesis
