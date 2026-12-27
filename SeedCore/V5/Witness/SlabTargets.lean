import SeedCore.V5.Witness.SlabDouble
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

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.RadialU SeedCore.V5.LockU
open Filter hiding join pi
open Topology
open Real (pi)

theorem shared_family (c : Couplings) (b : Mode) (q F : ℝ)
    (hy : c.gY = 0) (hv : vacuum c) :
    ∃! w : ℝ → Variables, Shared c b q (datum F) w ∧ induction (w 0) = F := by
  obtain ⟨w,⟨he,hf⟩,hu⟩ := massive_family c b q F hy hv
  exact ⟨w,⟨shared_witness hy hv he,hf⟩,fun y h => hu _ ⟨h.1.toMassive,h.2⟩⟩

/-- Both electromagnetic arrays initially zero. Either time direction
has the same, strictly signed second-order response. -/
theorem shared_current (c : Couplings) (b : Mode) {q : ℝ} (hq : q ≠ 0)
    (hy : c.gY = 0) (hv : vacuum c) :
    ∃ w, Shared c b q (datum 0) w ∧ Fixed (replicated (datum 0)) ∧
      (replicated (w 0)).1.2.1 = 0 ∧ (replicated (w 0)).2.2 = 0 ∧
      flux (currentR (quartet c b q) (replicated (w 0)).1) 2 0 0 = -2*q ∧
      induction (w 0) = 0 ∧
      Tendsto (fun t => induction (w t)/t^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-q)) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < -q * induction (w t) ∧ induction (w t) ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ induction (w t) ≠ 0 := by
  obtain ⟨w,hw,hf,he,hj,hs⟩ := spontaneous c b hq hy hv
  have hc := shared_witness hy hv hw
  refine ⟨w,hc,replicated_fixed _,?_,he,?_,hf,hs⟩
  · rw [hw.start]
    change sheet (pulse 0) = 0
    rw [pulse_zero,sheet_zero]
  · rw [hc.sources,drive_flux,hj]

/-- From zero magnetic field with a divergence-free electric kick, hit
a prescribed value exactly at π/4. The initial matter is unchanged. -/
theorem shared_target (c : Couplings) (b : Mode) (q F : ℝ)
    (hy : c.gY = 0) (hv : vacuum c) :
    ∃ v w, Shared c b q (kick v) w ∧ Fixed (replicated (kick v)) ∧
      |v - 2*F| ≤ width c.r q ∧ (replicated (w 0)).1.2.1 = 0 ∧
      induction (w 0) = 0 ∧ rate (w 0) = v ∧
      flux (currentR (quartet c b q) (replicated (w 0)).1) 2 0 0 = -2*q ∧
      induction (w (pi/4)) = F ∧
      (2*pi < |q*F| → Outside q ((replicated (w (pi/4))).1.2.1)) := by
  obtain ⟨v,w,hw,hv',ha,h₀,hj,hf,ho⟩ := prescribed_later c b q F hy hv
  refine ⟨v,w,shared_witness hy hv hw,replicated_fixed _,hv',ha,h₀,?_,?_,hf,ho⟩
  · rw [hw.start]; exact (launch_velocity _).2
  · rw [same_source,drive_flux,hj]

def high (q M : ℝ) (w : Variables) : Prop :=
  max M (2*pi) < |q * induction w| ∧ max M (2*pi) < |induction w| ∧
    Outside q (replicated w).1.2.1

theorem over_threshold {q M a : ℝ} {w : ℝ → Variables} {m r : ℝ} (hw : Dynamics m r q w)
    (ht : max M (2*pi) < |q * induction (w a)|)
    (hf : max M (2*pi) < |induction (w a)|) :
    ∀ᶠ t in 𝓝 a, high q M (w t) := by
  have hh := (flux_velocity hw a).continuousAt
  have h₁ := (continuousAt_const (y := q) |>.mul hh).abs.tendsto.eventually (eventually_gt_nhds ht)
  have h₂ := hh.abs.tendsto.eventually (eventually_gt_nhds hf)
  filter_upwards [h₁,h₂] with t h₁ h₂
  exact ⟨h₁,h₂,above_full_turn (A := sheet (w t).2.1) (i := 2) (j := 0) (x := 0)
    ((le_max_right M (2*pi)).trans_lt h₁)⟩

/-- The disagreement holds throughout an open time window, for all
masses and Wilson coefficients, including nonzero values of both. -/
theorem shared_huge (c : Couplings) (b : Mode) {q : ℝ} (hq : q ≠ 0) (M : ℝ)
    (hy : c.gY = 0) (hv : vacuum c) :
    ∃ v w, Shared c b q (kick v) w ∧ induction (w 0) = 0 ∧
      flux (currentR (quartet c b q) (replicated (w 0)).1) 2 0 0 = -2*q ∧
      induction (w (pi/4)) = largeFlux q M ∧ high q M (w (pi/4)) ∧
      ∀ᶠ t in 𝓝 (pi/4), high q M (w t) := by
  obtain ⟨v,w,h,_,_,_,h₀,_,hj,he,_⟩ := shared_target c b q (largeFlux q M) hy hv
  obtain ⟨h₁,h₂,_⟩ := large_bounds q M hq
  rw [← he] at h₁ h₂
  have hl := over_threshold h.spin h₁ h₂
  exact ⟨v,w,h,h₀,hj,he,hl.self_of_nhds,hl⟩

end SeedCore.V5.Slab
