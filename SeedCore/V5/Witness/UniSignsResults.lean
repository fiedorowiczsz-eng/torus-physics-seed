import SeedCore.V5.Witness.UniSignsExperiments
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

open SeedCore.V5.GaugeU SeedCore.V5.RadialU
open SeedCore.V5.B1Restrict (scalarBalanced_zero)

variable {u : SeedPair} (hu : normSq u = 1) {d : Model (Fin 2)}

open SeedCore.V5
open SeedCore.V5.B1Restrict (capEnergy capMagnetic halfBranch)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding pi join
open Topology
open Real (pi)

variable {h : Even (n 0)} {v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

/-- Both experiments in any physical Hopf frame. The first experiment
starts with neither Abelian field, the second with the same matter and
a chosen, divergence-free electric field. -/
structure Experiments (h : Even (n 0)) (c : Couplings) (b : Mode) (q M : ℝ) : Prop where
  current : ∃! z, Experiment hu h c b q 0 z ∧ TurnOn c b q z ∧
    (8*q^2 ≤ pi^2 → CapAgreement u q c z) ∧ ¬ B1Bridge.motion c q (archived u q z)
  injected : ∃ v, ∃! z : ℝ → Duo n, Experiment hu h c b q v z ∧ signal (z 0) = 0 ∧
    signal (z (pi/4)) = LightU.largeFlux q M ∧ (∀ᶠ t in 𝓝 (pi/4), Above q M (z t)) ∧
    ¬ B1Bridge.motion c q (archived u q z) ∧ ¬ B1General.motion c (capEnergy q) q (archived u q z)

theorem experiments (h : Even (n 0)) (b : Mode) (q : ℝ) (hq : q ≠ 0)
    (hl : 0 ≤ lam) (hv : lam = 0 ∨ scale^2 = 1) (M : ℝ) :
    Experiments hu h (PairN.params lam scale hl) b q M := by
  let c := PairN.params lam scale hl
  let d := duo c b q
  obtain ⟨⟨z,⟨hz,he,hc⟩,_⟩,v,w,⟨hw,hs,hh,ht,hn⟩,_⟩ := comparison h b q hq hl hv M
  have h₁ := experiment hu (c := c) rfl rfl hv hz
  have h₂ := experiment hu (c := c) rfl rfl hv hw
  refine ⟨⟨_,⟨h₁,turn_on hu he,fun ha => cap_view hu d ((hc u hu).1 ha),?_⟩,
    fun x hx => h₁.certified.unique _ hx.1.certified.start hx.1.certified.evolves⟩,
    v,_,⟨h₂,?_,?_,?_,?_⟩,fun x hx =>
      h₂.certified.unique _ hx.1.certified.start hx.1.certified.evolves⟩
  · rw [archived_view]; exact (hc u hu).2
  · rw [Function.comp_apply,view_signal]; exact hs
  · rw [Function.comp_apply,view_signal]; exact hh
  · simpa only [Above,Function.comp_apply,view_signal,view_potential] using ht
  · rw [archived_view]; exact hn u hu

theorem reach (h : Even (n 0)) (b : Mode) (hm : c.m = 0) (hr : c.r = 0)
    (hy : c.gY = 0) (hv : vacuum c) (hq : q ≠ 0) (B : ℝ) :
    ∃ v, |v - 2*B| ≤ Slab.width c.r q ∧ ∃! w : ℝ → Duo n, Experiment hu h c b q v w ∧
      signal (w 0) = 0 ∧ signal (w (pi/4)) = B ∧
      (2*pi < |q*B| → Outside q (w (pi/4)).1.2.1) := by
  obtain ⟨v,hv',z,⟨hz,h₀,h₁,h₂⟩,_⟩ := prescribe h b hm hr hy hv hq B
  have he := experiment hu hr hy hv hz
  refine ⟨v,hv',_,⟨he,?_⟩,fun y h => he.certified.unique y h.1.certified.start h.1.certified.evolves⟩
  simpa only [Function.comp_apply,view_signal,view_potential] using And.intro h₀ (And.intro h₁ h₂)

end SeedCore.V5.SignLock
