import SeedCore.V5.Witness.TwistTotals
import SeedCore.V5.Witness.TwistLaw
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

open SeedCore.V5.GaugeU SeedCore.V5.RadialU

variable {q C : ℝ} {a : SeedPair} (ha : normSq a = 1)
  {l v : ℝ} {hl : 0 ≤ l} {b : Mode}

structure Evolution (c : Couplings) (b : Mode) (q C : ℝ) (z : ℝ → World box Four) : Prop where
  certified : Certified (quartet c b q) (startAt ha c b q C) 0 z
  law : ∀ t, Law (quartet c b q) (z t)
  empty_fields : (z 0).1.2.1 = 0 ∧ (z 0).2.2 = 0
  initial_current : currentR (quartet c b q) (z 0).1 = stripe (q * C^2)
  particles : ∀ t, Product.particles (quartet c b q) (z t) = 72 * C^2
  energy : ∀ t, Product.energy (quartet c b q) (z t) = 72*C^2 * Real.sin pitch
  embedded : embeddedJRMaxwell a c.m c.r c.gY q (detector ∘ z)
    (fun t => (z t).1.2.1) (fun t => (z t).2.2)
  reduced : ∃ r : ℝ → State2 box, r 0 = initial C ∧ MaxwellPath c q r ∧
    ∀ t, FrozenState c b q a (r t) (z t) ∧ twoSpeciesGauss q (r t).1.1 (r t).1.2 (r t).2.2 = 0 ∧
      ∀ x, diracDensity ((r t).1.2 x) = C^2 ∧ diracDensity ((r t).1.1 x) = C^2 ∧
        (r t).1.2 x ≠ 0 ∧ (r t).1.1 x ≠ 0

theorem Orbit.evolution (s : Orbit (strength q C)) (hq : q ≠ 0) (hC : 0 < C)
    (hv : l = 0 ∨ v^2 = 1) :
    Evolution ha (PairN.params l v hl) b q C (liftAt ha (PairN.params l v hl) b s) := by
  let c := PairN.params l v hl
  let z := liftAt ha c b s
  have hr : MaxwellPath c q s.sample := s.maxwell hq
  have h₀ := Maxwell_certificate c b q rfl hv s.initial hr
  have h : Certified (quartet c b q) (startAt ha c b q C) 0 z :=
    gauge_certified _ (axisGauge (fun _ => ha)) 0 h₀
  have hf (t : ℝ) : FrozenState c b q a (s.sample t) (z t) := frozen_state ha c b q rfl hv _
  refine ⟨h,fun t => (hf t).gauss.mpr (s.neutral t),?_,s.current ha c b rfl hq,s.number ha c b,
    ?_,?_,s.sample,s.initial,hr,fun t => ⟨hf t,s.neutral t,s.populated hC t⟩⟩
  · have hA := (hf 0).potential
    have hE := (hf 0).electric
    rw [s.initial] at hA hE
    exact ⟨hA,hE⟩
  · intro t
    have he := (hf 0).energy
    rw [s.initial] at he
    exact ((h.energy_all t).trans (h.energy_all 0).symm).trans (he.trans (spin_energy hq C))
  · have hd : detector ∘ z = fun t => join a (s.sample t).1.2 (s.sample t).1.1 :=
      funext fun t => (hf t).spin
    have hA := funext (fun t => (hf t).potential)
    have hE := funext (fun t => (hf t).electric)
    change embeddedJRMaxwell a 0 0 0 q (detector ∘ z) (fun t => (z t).1.2.1) (fun t => (z t).2.2)
    rw [hd,hA,hE]
    exact (embeddedJRMaxwell_iff_twoSpecies ha 0 0 q _ _
      (fun t => (s.sample t).1.2) (fun t => (s.sample t).1.1)).mpr hr

end SeedCore.V5.Twist
