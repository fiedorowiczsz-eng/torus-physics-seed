import SeedCore.V5.Witness.SlabOrbit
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

open Real

/-- Twice the amplitude of the frequency-two oscillator in a rotating
frame. The derivative sees only the applied current. -/
def rotating (B V : ℝ → ℝ) (t : ℝ) :=
  Real.cos (2*t) * V t + 2 * Real.sin (2*t) * B t

theorem rotating_rate {B V J : ℝ → ℝ}
    (hB : ∀ t, HasDerivAt B (V t) t)
    (hV : ∀ t, HasDerivAt V (J t - 4 * B t) t) (t : ℝ) :
    HasDerivAt (rotating B V) (Real.cos (2*t) * J t) t := by
  have hh := (hasDerivAt_id' t).const_mul 2
  have hc := (Real.hasDerivAt_cos (2*t)).comp t hh
  have hs := (Real.hasDerivAt_sin (2*t)).comp t hh
  refine ((hc.mul (hV t)).add ((hs.const_mul 2).mul (hB t))).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem rotation_bound {B V J : ℝ → ℝ} {M t : ℝ}
    (hB : ∀ t, HasDerivAt B (V t) t)
    (hV : ∀ t, HasDerivAt V (J t - 4 * B t) t) (hJ : ∀ s, |J s| ≤ M)
    (ht : 0 < t) :
    |rotating B V t - V 0| ≤ M * t := by
  have hh := rotating_rate hB hV
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope (rotating B V)
    (fun s => Real.cos (2*s) * J s) ht
    (continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt).continuousOn
    (fun x _ => hh x)
  rw [sub_zero,show rotating B V 0 = V 0 by simp [rotating]] at he
  rw [← (eq_div_iff ht.ne').mp he,abs_mul,abs_of_pos ht,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
      ((one_mul _).le.trans (hJ _))) ht.le

theorem quarter_turn {B V J : ℝ → ℝ} {M : ℝ}
    (hB : ∀ t, HasDerivAt B (V t) t)
    (hV : ∀ t, HasDerivAt V (J t - 4 * B t) t) (hJ : ∀ s, |J s| ≤ M) :
    |2 * B (π/4) - V 0| ≤ M * (π/4) := by
  have h := rotation_bound hB hV hJ (t := π/4) (by positivity)
  simpa only [rotating,show 2 * (π/4) = π/2 by ring,Real.cos_pi_div_two,
    Real.sin_pi_div_two,mul_one,zero_mul,zero_add] using h

/-- At every odd quarter-period the displacement has alternating sign
up to a uniform linear envelope in time. -/
theorem odd_turn {B V J : ℝ → ℝ} {M : ℝ}
    (hB : ∀ t, HasDerivAt B (V t) t)
    (hV : ∀ t, HasDerivAt V (J t - 4 * B t) t) (hJ : ∀ s, |J s| ≤ M) (k : ℕ) :
    let T := (π/2 + k*π)/2
    |2 * (-1:ℝ)^k * B T - V 0| ≤ M * T := by
  intro T
  have h := rotation_bound hB hV hJ (t := T) (by unfold T; positivity)
  simpa only [rotating,show 2 * T = π/2 + k*π by unfold T; ring,
    Real.cos_add_nat_mul_pi,Real.sin_add_nat_mul_pi,Real.cos_pi_div_two,
    Real.sin_pi_div_two,mul_one,mul_zero,zero_mul,zero_add] using h

end SeedCore.V5.Slab
