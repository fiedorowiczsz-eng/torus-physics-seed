import SeedCore.V5.Witness.TwistCompact
import SeedCore.V5.Witness.TwistStrong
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

variable {a : SeedPair} (ha : normSq a = 1) {l v : ℝ} {hl : 0 ≤ l} {b : Mode}
  {q C : ℝ} {z : ℝ → World box Four}

/-- One unrestricted Hamiltonian trajectory. The statements about Wilson
and the capped dynamics compare its actual measured fields and spinor. -/
structure Induced (c : Couplings) (b : Mode) (q C : ℝ) (z : ℝ → World box Four) : Prop where
  full : Evolution ha c b q C z
  tests : Comparison a c q z
  sharp : Range q C (fun t => (z t).1.2.1)
  electric : currentR (quartet c b q) (z 0).1 2 0 ≠ 0
  immediate : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ Synthesis.field (z t) ≠ 0
  wilson : ¬ B1Bridge.motion c q (comparePath a q z)
  capped : CapMatch a q c z ↔ q^2*C^2 * drop (pi/4) ≤ (pi/4)^2
  cap_motion : B1General.motion c (capEnergy q) q (comparePath a q z) ↔ CapMatch a q c z
  surge : pi^2 < Real.sqrt 3 * q^2 * C^2 →
    (∃ t : ℝ, 0 < t ∧ ∀ᶠ t' in 𝓝 t,
      2*pi < q * Synthesis.field (z t') ∧ Outside q (z t').1.2.1) ∧
      ¬ B1General.motion c (capEnergy q) q (comparePath a q z)

theorem Orbit.induced (s : Orbit (strength q C)) (hq : q ≠ 0) (hC : 0 < C)
    (hv : l = 0 ∨ v^2 = 1) :
    Induced ha (PairN.params l v hl) b q C (liftAt ha (PairN.params l v hl) b s) := by
  let c := PairN.params l v hl
  let z := liftAt ha c b s
  have he : Evolution ha c b q C z := s.evolution ha hq hC hv
  have hc : Comparison a c q z := s.comparison ha b hq hv
  have hf (t : ℝ) : FrozenState c b q a (s.sample t) (z t) := frozen_state ha c b q rfl hv _
  have hr : Range q C (fun t => (z t).1.2.1) := by
    rw [funext fun t => (hf t).potential]
    exact s.range hq hC
  refine ⟨he,hc,hr,?_,hr.excites,?_,(hc.cap_iff he hq).trans hr.branch,
    hc.motion_iff he hq,fun h => ⟨hr.window hq h,?_⟩⟩
  · rw [he.initial_current]
    simp [stripe,hq,hC.ne']
  · intro hm
    obtain ⟨t,_,_,ht⟩ := hr.excites 1 one_pos
    have hz := ((B1Bridge.simultaneous (c := c) ha hq he.embedded).mp hm).1 t
    exact ht (congrFun (congrFun (congrFun hz 2) 0) 0)
  · intro hm
    exact hr.not_capped h ((hc.motion_iff he hq).mp hm).branch

theorem self_driven (b : Mode) (hq : q ≠ 0) (hC : 0 < C) (hv : l = 0 ∨ v^2 = 1) :
    ∃! z, Induced ha (PairN.params l v hl) b q C z := by
  obtain ⟨s⟩ := global (strength q C)
  have he : Induced ha (PairN.params l v hl) b q C _ := s.induced ha hq hC hv
  exact ⟨_,he,fun _ hy => he.full.certified.unique _ hy.full.certified.start
    hy.full.certified.evolves⟩

theorem self_iff {ha : normSq a = 1} (hq : q ≠ 0) (hC : 0 < C) (hv : l = 0 ∨ v^2 = 1) :
    Induced ha (PairN.params l v hl) b q C z ↔
      z 0 = startAt ha (PairN.params l v hl) b q C ∧ Motion (quartet (PairN.params l v hl) b q) z := by
  refine ⟨fun h => ⟨h.full.certified.start,h.full.certified.evolves⟩,fun h => ?_⟩
  obtain ⟨w,hw,_⟩ := self_driven ha (hl := hl) b hq hC hv
  exact (hw.full.certified.unique z h.1 h.2).symm ▸ hw

end SeedCore.V5.Twist
