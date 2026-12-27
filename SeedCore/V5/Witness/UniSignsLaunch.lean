import SeedCore.V5.Witness.UniSignsGrid
import SeedCore.V5.Witness.LightUWitness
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

namespace SeedCore.V5.SignLock

open SeedCore.V5.Product SeedCore.V5.Product.Flavour SeedCore.V5.SpinU SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (axis currentAligned densityAligned scalarBalanced)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}

open Filter hiding pi join
open Topology
open Real (pi)

theorem both (h : Even (n 0)) {c : Couplings} (b : Mode)
    (hm : c.m = 0) (hr : c.r = 0) (hy : c.gY = 0) (hv : RadialU.vacuum c)
    {q : ℝ} (hq : q ≠ 0) (M : ℝ) :
    (∃! z, Exact h c b q 0 z ∧ Excitation h c b q z) ∧
    ∃ v, ∃! z : ℝ → Duo n, Exact h c b q v z ∧ signal (z 0) = 0 ∧
      signal (z (pi/4)) = LightU.largeFlux q M ∧ Above q M (z (pi/4)) ∧
      ∀ᶠ t in 𝓝 (pi/4), Above q M (z t) := by
  obtain ⟨⟨z,⟨hw,h₀⟩,_⟩,v,_,y,⟨hw',he,_,_⟩,_⟩ :=
    joint_witnesses h c b (LightU.largeFlux q M) hq hy hv
  have hc := of_replica hm hr hy hv hw
  have hc' := of_replica hm hr hy hv hw'
  obtain ⟨h₁,h₂,_⟩ := LightU.large_bounds q M hq
  rw [← he] at h₁ h₂
  have ht := large_time hw'.toLaunch h₁ h₂
  exact ⟨⟨z,⟨hc,h₀⟩,fun x hh =>
    hw.pair.certified.unique x hh.1.full.pair.certified.start hh.1.full.pair.certified.evolves⟩,
    v,y,⟨hc',hw'.signal_zero,he,ht.self_of_nhds,ht⟩,
    fun x hh => hw'.pair.certified.unique x hh.1.full.pair.certified.start
      hh.1.full.pair.certified.evolves⟩

/-- The selected target is an equality, even if it is an integral
number of turns, where a compact representative loses the flux. -/
theorem prescribe (h : Even (n 0)) {c : Couplings} (b : Mode)
    (hm : c.m = 0) (hr : c.r = 0) (hy : c.gY = 0) (hv : RadialU.vacuum c)
    {q : ℝ} (hq : q ≠ 0) (B : ℝ) :
    ∃ v, |v - 2*B| ≤ Slab.width c.r q ∧ ∃! z : ℝ → Duo n, Exact h c b q v z ∧
      signal (z 0) = 0 ∧ signal (z (pi/4)) = B ∧
      (2*pi < |q*B| → Outside q (z (pi/4)).1.2.1) := by
  obtain ⟨_,v,hv',y,⟨hw,he,ho,_⟩,_⟩ := joint_witnesses h c b B hq hy hv
  exact ⟨v,hv',y,⟨of_replica hm hr hy hv hw,hw.signal_zero,he,ho⟩,
    fun x hh => hw.pair.certified.unique x hh.1.full.pair.certified.start
      hh.1.full.pair.certified.evolves⟩

end SeedCore.V5.SignLock
