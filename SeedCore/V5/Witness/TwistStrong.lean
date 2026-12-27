import SeedCore.V5.Witness.TwistRange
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

variable {q C : ℝ} {A : ℝ → LinkArray box}

theorem Range.window (h : Range q C A) (hq : q ≠ 0) (hC : pi^2 < Real.sqrt 3 * q^2 * C^2) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ t' in 𝓝 t,
      2*pi < q * flux (A t') 2 0 0 ∧ Outside q (A t') := by
  obtain ⟨t,ht,he⟩ := h.strong.mpr hC
  rw [abs_of_nonneg (h.sign t)] at he
  refine ⟨t,ht,?_⟩
  filter_upwards [h.continuous.continuousAt.eventually (lt_mem_nhds he)] with r hr
  refine ⟨hr,(outside_iff hq _).mpr ⟨2,0,0,?_⟩⟩
  rw [abs_of_nonneg (h.sign r)]
  linarith [Real.pi_pos]

theorem Range.excites (h : Range q C A) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ flux (A t) 2 0 0 ≠ 0 := by
  obtain ⟨t,ht,hp,he⟩ := ((h.near.filter_mono (nhdsGT_le_nhdsNE 0)).and
    ((eventually_mem_nhdsWithin).and ((gt_mem_nhds hε).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨t,hp,he,right_ne_zero_of_mul ht.ne'⟩

theorem Range.not_capped (h : Range q C A) (hC : pi^2 < Real.sqrt 3 * q^2 * C^2) :
    ¬∀ t, SeedCore.V5.B1Restrict.halfBranch q (A t) := by
  obtain ⟨t,_,he⟩ := h.strong.mpr hC
  intro hc
  linarith [hc t 2 0 0,Real.pi_pos]

/-- Every level below the exact upper envelope is exceeded, solely by
increasing the common positive matter amplitude at fixed nonzero charge. -/
theorem amplitude_for {r : ℝ} (hq : q ≠ 0) (hr : 0 < r) (hr' : r < rim) :
    ∃ C : ℝ, 0 < C ∧ r^2 < q^2*C^2 * drop r := by
  have hd := release hr hr'
  have hp : 0 < q^2 * drop r := by positivity
  let a := r^2 / (q^2 * drop r)
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨a+1,by linarith,?_⟩
  have he : a < (a+1)^2 := by nlinarith
  have hh := (div_lt_iff₀ hp).mp he
  linarith

end SeedCore.V5.Twist
