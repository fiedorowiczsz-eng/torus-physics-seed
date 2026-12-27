import SeedCore.V5.Witness.TwistWitness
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

variable {a : SeedPair} (ha : normSq a = 1) {l v : ℝ} {hl : 0 ≤ l} {q : ℝ}

/-- The exact supremum over *all amplitudes* at any fixed charge of this
filled 4×3×3 family. Neither the charge nor the Hamiltonian is varied. -/
theorem envelope_iff (b : Mode) (hq : q ≠ 0) (hv : l = 0 ∨ v^2 = 1) {M : ℝ} (hM : 0 < M) :
    (∃ C : ℝ, 0 < C ∧ ∃! z, Induced ha (PairN.params l v hl) b q C z ∧
        ∃ t : ℝ, 0 < t ∧ M < |q * Synthesis.field (z t)|) ↔ M < 10*pi/3 := by
  constructor
  · rintro ⟨_,_,_,⟨he,t,_,ht⟩,_⟩
    exact ht.trans (he.sharp.ceiling t)
  · intro hm
    have hr : M/2 < rim := by unfold rim; linarith
    obtain ⟨C,hC,h⟩ := amplitude_for hq (half_pos hM) hr
    obtain ⟨z,hz,hu⟩ := self_driven ha (hl := hl) b hq hC hv
    obtain ⟨t,ht,he⟩ := (hz.sharp.crossing (M/2) (half_pos hM)).mpr ⟨hr,h⟩
    rw [show 2*(M/2) = M by ring] at he
    exact ⟨C,hC,z,⟨hz,t,ht,he⟩,fun w hw => hu w hw.1⟩

theorem weak_threshold : (pi/4)^2 * (1/2)^2 * drop (pi/4) ≤ (pi/4)^2 := by
  have hd : drop (pi/4) ≤ 2 := by
    unfold drop
    linarith [Real.sin_le_one pitch,Real.neg_one_le_sin (pitch+pi/4)]
  nlinarith only [sq_nonneg pi,mul_le_mul_of_nonneg_left hd (sq_nonneg pi)]

theorem strong_threshold : pi^2 < Real.sqrt 3 * (pi/4)^2 * 4^2 := by
  have hp := start_sine
  rw [sin_pitch] at hp
  have hh : 1 < Real.sqrt 3 := by linarith
  nlinarith only [mul_lt_mul_of_pos_right hh (pow_pos Real.pi_pos 2)]

def Filled (a : SeedPair) (c : Couplings) (z : ℝ → World box Four) : Prop :=
  (∃ t : ℝ, 0 < t ∧ ∀ᶠ t' in 𝓝 t,
    8 < Synthesis.field (z t') ∧ 2*pi < (pi/4) * Synthesis.field (z t') ∧
      Outside (pi/4) (z t').1.2.1) ∧
  ¬ B1Bridge.motion c (pi/4) (comparePath a (pi/4) z) ∧
  ¬ B1General.motion c (capEnergy (pi/4)) (pi/4) (comparePath a (pi/4) z)

theorem same_zero_fields (b : Mode) :
    let c := PairN.params 1 1 (by norm_num)
    (∃! z, Induced ha c b (pi/4) (1/2) z ∧ CapMatch a (pi/4) c z) ∧
    ∃! z, Induced ha c b (pi/4) 4 z ∧ Filled a c z := by
  have hp : pi/4 ≠ 0 := by positivity
  have hv : (1:ℝ) = 0 ∨ (1:ℝ)^2 = 1 := Or.inr (by norm_num)
  obtain ⟨w,hw,hu⟩ := self_driven ha (hl := by norm_num) b hp (show (0:ℝ) < 1/2 by norm_num) hv
  obtain ⟨z,hz,hu'⟩ := self_driven ha (hl := by norm_num) b hp (show (0:ℝ) < 4 by norm_num) hv
  obtain ⟨⟨t,ht,he⟩,hf⟩ := hz.surge strong_threshold
  refine ⟨⟨w,⟨hw,hw.capped.mpr weak_threshold⟩,fun y h => hu y h.1⟩,
    z,⟨hz,⟨t,ht,?_⟩,hz.wilson,hf⟩,fun y h => hu' y h.1⟩
  filter_upwards [he] with r hr
  refine ⟨?_,hr⟩
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ pi/4 by positivity)
  linarith [hr.1]

end SeedCore.V5.Twist
