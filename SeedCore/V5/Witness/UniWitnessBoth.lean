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

/-- Zero magnetic and electric fields at the start. The current is the
source of a field of definite sign on both sides of zero. -/
def Driven (h : Even (n 0)) (c : Couplings) (b : Mode) (q : ℝ)
    (w : ℝ → World n Four) : Prop :=
  Realized hu h c b q 0 w ∧ (w 0).2.2 = 0 ∧ currentR (quartet c b q) (w 0).1 2 0 ≠ 0 ∧
  Tendsto (fun t => field (w t) / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-q)) ∧
  (∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < -q * field (w t) ∧ field (w t) ≠ 0) ∧
  (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ field (w t) ≠ 0) ∧
  ¬ B1Bridge.motion c q (comparePath u q w) ∧
  (c.m = 0 → c.r = 0 → 8*q^2 ≤ pi^2 → CapMatch u q c w)

def Strong (q M : ℝ) (s : World n Four) : Prop :=
  max M (2*pi) < |q * field s| ∧ max M (2*pi) < |field s| ∧ Outside q s.1.2.1

def Injected (h : Even (n 0)) (c : Couplings) (b : Mode) (q M v : ℝ)
    (w : ℝ → World n Four) : Prop :=
  Realized hu h c b q v w ∧ field (w (pi/4)) = LightU.largeFlux q M ∧
  (∀ᶠ t in 𝓝 (pi/4), Strong q M (w t)) ∧
  ¬ B1Bridge.motion c q (comparePath u q w) ∧
  ¬ B1General.motion c (capEnergy q) q (comparePath u q w)

theorem driven (h : Even (n 0)) (c : Couplings) (b : Mode) (hy : c.gY = 0)
    (hv : vacuum c) (hq : q ≠ 0) : ∃! w, Driven hu h c b q w := by
  obtain ⟨⟨z,⟨hz,he⟩,_⟩,_⟩ := joint_witnesses h c b 0 hq hy hv
  have hw := realize hu hy hv hz
  obtain ⟨t,_,_,ht⟩ := he.immediate 1 one_pos
  refine ⟨_,⟨hw,he.electric_zero,?_,?_,?_,?_,hw.wilson_fails hy hq (t := t) ?_,?_⟩,
    fun x hx => hw.certified.unique _ hx.1.certified.start hx.1.certified.evolves⟩
  · rw [hw.initial_current]
    exact mul_ne_zero (by norm_num) hq
  · simpa only [Function.comp_apply,put_field] using he.limit
  · simpa only [Function.comp_apply,put_field] using he.signed
  · simpa only [Function.comp_apply,put_field] using he.immediate
  · rw [Function.comp_apply,put_field]; exact ht
  · intro hm hr hs
    exact cap_experiment hu hm hr hy hv hq hz (by nlinarith only [hs])

theorem injected (h : Even (n 0)) (c : Couplings) (b : Mode) (hy : c.gY = 0)
    (hv : vacuum c) (hq : q ≠ 0) (M : ℝ) : ∃ v, ∃! w, Injected hu h c b q M v w := by
  obtain ⟨_,v,_,z,⟨hz,ht,_,_⟩,_⟩ := joint_witnesses h c b (LightU.largeFlux q M) hq hy hv
  have hw := realize hu hy hv hz
  obtain ⟨ha,hb,_⟩ := LightU.large_bounds q M hq
  rw [← ht] at ha hb
  have ht' : ∀ᶠ t in 𝓝 (pi/4), Strong q M ((put hu c b q ∘ z) t) := by
    simpa only [Strong,Function.comp_apply,put_field,put_potential,Above] using
      large_time hz.toLaunch ha hb
  have ho := ht'.self_of_nhds
  have hp : 0 < max M (2*pi) := (show 0 < 2*pi by positivity).trans_le (le_max_right _ _)
  exact ⟨v,_,⟨hw,(put_field hu c b q (z (pi/4))).trans ht,ht',
    hw.wilson_fails hy hq (abs_pos.mp (hp.trans ho.2.1)),hw.cap_fails hy hq ho.2.2⟩,
    fun x hx => hw.certified.unique _ hx.1.certified.start hx.1.certified.evolves⟩

end SeedCore.V5.Synthesis
