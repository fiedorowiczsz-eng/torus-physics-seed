import SeedCore.V5.Sector.UniSignsFull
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

variable {h : Even (n 0)} {v : ℝ} {z : ℝ → Duo n}

/-- Compatible realizations in both multiplicities, with individual
alignment in the full two-flavour dynamics and the measured L5 field. -/
structure Exact (h : Even (n 0)) (c : Couplings) (b : Mode)
    (q v : ℝ) (z : ℝ → Duo n) : Prop where
  full : ReplicatedLaunch h c b q v z
  initial_fixed : mirror (start h v) = start h v
  stays : ∀ t, InSlice c b q (z t)
  maxwell : ∀ u, normSq u = 1 → embeddedJRMaxwell u 0 0 0 q
    (take u ∘ z) (fun t => (z t).1.2.1) (fun t => (z t).2.2)
  gauss : ∀ u, normSq u = 1 → ∀ t,
    jrGauss u q 0 (take u (z t),(z t).1.2.1,(z t).2.2) = 0

theorem of_replica (hm : c.m = 0) (hr : c.r = 0) (hy : c.gY = 0)
    (hv : RadialU.vacuum c) (hw : ReplicatedLaunch h c b q v z) :
    Exact h c b q v z := by
  have hc := hw.pair.certified
  have he : mirror (z 0) = z 0 := by rw [hc.start,initial]
  refine ⟨hw,initial h v,slice hm hr hy hv hc.evolves he,?_,?_⟩
  · intro u hu
    apply (embeddedJRMaxwell_iff_twoSpecies hu 0 0 q _ _ (readP ∘ z) (readD ∘ z)).mpr
    simpa only [hm,hr] using hw.pair.v4
  · intro u hu t
    have he := jrGauss_twoSpecies hu q (z t).2.2 (readP (z t)) (readD (z t))
    funext x
    simpa [take,jrGauss] using (congrFun he x).trans (hw.pair.gauss_v4 t x)

theorem initial_only (h : Even (n 0)) (hm : c.m = 0) (hr : c.r = 0)
    (hy : c.gY = 0) (hv : RadialU.vacuum c) (v : ℝ) (z : ℝ → Duo n) :
    Exact h c b q v z ↔ z 0 = start h v ∧ Motion (duo c b q) z := by
  rw [← replicated_iff h c b q v hy hv]
  exact ⟨Exact.full,of_replica hm hr hy hv⟩

def Above (q M : ℝ) (s : Duo n) : Prop :=
  max M (2*pi) < |q * signal s| ∧ max M (2*pi) < |signal s| ∧ Outside q s.1.2.1

theorem large_time (w : Launch h c b q v z) {M a : ℝ}
    (ht : max M (2*pi) < |q * signal (z a)|)
    (hf : max M (2*pi) < |signal (z a)|) :
    ∀ᶠ t in 𝓝 a, Above q M (z t) := by
  have h₀ := (w.velocity a).continuousAt
  have h₁ := (continuousAt_const (y := q) |>.mul h₀).abs.tendsto.eventually (eventually_gt_nhds ht)
  have h₂ := h₀.abs.tendsto.eventually (eventually_gt_nhds hf)
  filter_upwards [h₁,h₂] with t h₁ h₂
  exact ⟨h₁,h₂,above_full_turn (A := (z t).1.2.1) (i := 2) (j := 0) (x := 0)
    ((le_max_right M (2*pi)).trans_lt h₁)⟩

end SeedCore.V5.SignLock
