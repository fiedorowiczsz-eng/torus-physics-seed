import SeedCore.V5.Witness.TwistEnergy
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

theorem sin_scale {x z : ℝ} (hx : 0 < x) (hπ : x ≤ pi) (hz : 0 < z) (hz' : z < 1) :
    z * Real.sin x < Real.sin (z*x) := by
  simpa only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add] using
    strictConcaveOn_sin_Icc.2 ⟨le_rfl,Real.pi_pos.le⟩ ⟨hx.le,hπ⟩
      hx.ne (sub_pos.mpr hz') hz (sub_add_cancel _ _)

theorem versed (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x/2)^2 := by
  have he := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2) = x by ring] at he
  rw [he]
  ring

/-- Strict decrease of the energy release per squared displacement, up to π. -/
theorem shape {x z : ℝ} (hx : 0 < x) (hπ : x ≤ pi) (hz : 0 < z) (hz' : z < 1) :
    z^2 * drop x < drop (z*x) := by
  have h₁ := sin_scale hx hπ hz hz'
  have h₂ := sin_scale (half_pos hx) (by linarith : x/2 ≤ pi) hz hz'
  rw [show z*(x/2) = z*x/2 by ring] at h₂
  have hp := mul_nonneg hz.le (Real.sin_nonneg_of_nonneg_of_le_pi (half_pos hx).le (by linarith))
  have hs : (z * Real.sin (x/2))^2 ≤ Real.sin (z*x/2)^2 := by nlinarith
  rw [mul_pow] at hs
  have h₃ : z^2 * Real.sin x < Real.sin (z*x) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith : z^2 ≤ z)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.le hπ)) h₁
  rw [drop_eq,drop_eq,versed,versed]
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.sin pitch by linarith [start_sine])]

theorem after_pi {x : ℝ} (hx : pi ≤ x) (hx' : x ≤ 2*pi) : drop x ≤ drop pi := by
  have h : Real.sin x ≤ 0 := by
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx) (by linarith : x-pi ≤ pi)
    rwa [Real.sin_sub_pi,neg_nonneg] at hs
  rw [drop_pi,drop_eq]
  nlinarith [mul_nonneg (show 0 ≤ Real.sin pitch by linarith [start_sine])
    (show 0 ≤ 1 + Real.cos x by linarith [Real.neg_one_le_cos x])]

theorem before_zero {x : ℝ} (hx : -(pi/6) ≤ x) (hx' : x < 0) : drop x < 0 := by
  rw [drop,sub_neg]
  have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(pi/2) ≤ pi/3) (by linarith : pi/3-x ≤ pi/2)
    (by linarith)
  rw [show pitch = pi - pi/3 by unfold pitch; ring,
    show pi-pi/3+x = pi-(pi/3-x) by ring,Real.sin_pi_sub,Real.sin_pi_sub]
  exact h

end SeedCore.V5.Twist
