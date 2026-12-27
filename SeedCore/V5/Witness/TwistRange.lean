import SeedCore.V5.Witness.TwistField
import SeedCore.V5.Witness.TwistEnvelope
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

open SeedCore.V5.B1Restrict

variable {q C : ℝ}

/-- The exact tests here concern a specified profile, and impose no restriction
on real Maxwell fields available in other profiles. -/
structure Range (q C : ℝ) (A : ℝ → LinkArray box) : Prop where
  starts : A 0 = 0
  jet : Onset.Jet (fun t => flux (A t) 2 0 0) 2 (q * C^2)
  near : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < q * flux (A t) 2 0 0
  sign : ∀ t, 0 ≤ q * flux (A t) 2 0 0
  ceiling : ∀ t, |q * flux (A t) 2 0 0| < 10*pi/3
  continuous : Continuous (fun t => q * flux (A t) 2 0 0)
  crossing : ∀ r : ℝ, 0 < r →
    ((∃ t : ℝ, 0 < t ∧ 2*r < |q * flux (A t) 2 0 0|) ↔
      r < 5*pi/3 ∧ r^2 < q^2 * C^2 * drop r)
  strong : (∃ t : ℝ, 0 < t ∧ 2*pi < |q * flux (A t) 2 0 0|) ↔
    pi^2 < Real.sqrt 3 * q^2 * C^2
  branch : (∀ t, halfBranch q (A t)) ↔ q^2*C^2 * drop (pi/4) ≤ (pi/4)^2

theorem Orbit.nearby {K : ℝ} (s : Orbit K) (hK : 0 < K) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < s.u t := by
  have he := s.origin
  unfold Onset.Jet at he
  filter_upwards [he.eventually (lt_mem_nhds (show 0 < K/4 by positivity)),self_mem_nhdsWithin]
    with t ht ht'
  have hn : t ≠ 0 := ht'
  simpa only [zero_mul] using (lt_div_iff₀ (sq_pos_of_ne_zero hn)).mp ht

theorem Orbit.range (s : Orbit (strength q C)) (hq : q ≠ 0) (hC : 0 < C) :
    Range q C (fun t => (s.sample t).2.1) := by
  have hK := strength_pos hq hC
  have he (t : ℝ) : |q * flux (s.sample t).2.1 2 0 0| = 2 * |s.u t| := by
    rw [s.angle hq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨by rw [s.initial]; rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hh := s.origin.scale (2/q)
    rw [show (2/q)*(strength q C/4) = q*C^2 by unfold strength; field_simp; ring] at hh
    exact hh.congr fun t => by rw [s.face]; ring
  · filter_upwards [s.nearby hK] with t ht
    rw [s.angle hq]
    positivity
  · intro t
    rw [s.angle hq]
    exact mul_nonneg (by norm_num) (s.nonnegative hK t)
  · intro t
    rw [he,abs_of_nonneg (s.nonnegative hK t)]
    have hh := s.edge t
    unfold rim at hh
    linarith
  · simp only [s.angle hq]
    exact continuous_const.mul s.continuous
  · intro r hr
    simp only [he,mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),s.exact_range hK hr,
      rim,strength]
    apply and_congr_right
    intro _
    constructor <;> intro h <;> linarith
  · simp only [he,mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),s.large hK,
      sin_pitch,strength]
    constructor <;> intro h <;> linarith
  · simp only [s.branch hq,s.stays hK (show 0 < pi/4 by positivity) (by linarith [Real.pi_pos]),
      strength]
    constructor <;> intro h <;> linarith

end SeedCore.V5.Twist
