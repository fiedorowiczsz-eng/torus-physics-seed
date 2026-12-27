import SeedCore.V5.Sector.RadialUPeriod

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! The clock parametrizes a quartic oscillator at λ=8k² and source 9k².
In the energy identity the two turning points are 1/2 and 1. No division
by the Higgs velocity is needed, including at a turning point. -/

namespace Quartic

variable {k : ℝ} (z : Orbit k)

theorem angular_sq (k x : ℝ) :
    angular k x ^ 2 = k ^ 2 * ((Real.cos x + 6) ^ 2 - 13) := by
  rw [angular, mul_pow, Real.sq_sqrt (radicand_pos x).le]
  rfl

theorem Orbit.angular_deriv (t : ℝ) :
    HasDerivAt (fun s => angular k (z.angle s))
      (-(k ^ 2) * (Real.cos (z.angle t) + 6) * Real.sin (z.angle t)) t := by
  have hh := ((((z.turn t).cos.add_const 6).pow 2).sub_const 13)
  have he : HasDerivAt (fun s => Real.sqrt (radicand (z.angle s)))
      ((2 * (Real.cos (z.angle t) + 6) *
        (-Real.sin (z.angle t) * angular k (z.angle t))) /
        (2 * Real.sqrt (radicand (z.angle t)))) t := by
    refine (hh.sqrt (radicand_pos (z.angle t)).ne').congr_deriv ?_
    simp only [radicand, Pi.pow_apply]
    push_cast
    ring
  refine (he.const_mul k).congr_deriv ?_
  have hp := (Real.sqrt_pos.mpr (radicand_pos (z.angle t))).ne'
  unfold angular
  field_simp

theorem Orbit.radius_deriv (t : ℝ) : HasDerivAt z.radius (z.velocity t) t := by
  refine (((z.turn t).cos.const_add 3).div_const 4).congr_deriv ?_
  rfl

theorem Orbit.velocity_deriv {c : Couplings} (hl : c.lam = 8 * k ^ 2)
    (hv : c.v ^ 2 = 1) (t : ℝ) :
    HasDerivAt z.velocity (-slope c (z.radius t) - 9 * k ^ 2) t := by
  refine ((((z.turn t).sin.neg.mul (z.angular_deriv t)).div_const 4)).congr_deriv ?_
  rw [slope, hl, hv, Orbit.radius, value, Pi.neg_apply]
  linear_combination
    -(Real.cos (z.angle t) / 4) * angular_sq k (z.angle t) +
    (k ^ 2 * (Real.cos (z.angle t) + 6) / 4) * Real.sin_sq_add_cos_sq (z.angle t)

def phase (z : Orbit k) (s m y t : ℝ) : ℝ := s * (m * t + y * z.integral t)

theorem phase_deriv (s m y t : ℝ) :
    HasDerivAt (phase z s m y) (s * (m + y * z.radius t)) t := by
  refine ((((hasDerivAt_id' t).const_mul m).add ((z.primitive t).const_mul y)).const_mul s).congr_deriv ?_
  rw [mul_one]
  rfl

end Quartic

end SeedCore.V5.RadialU
