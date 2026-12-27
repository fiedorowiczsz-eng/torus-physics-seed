import SeedCore.V5.Witness.TwistShape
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

def budget (K x : ℝ) := 2*K*drop x - 4*x^2

variable {K : ℝ}

theorem Orbit.continuous (s : Orbit K) : Continuous s.u :=
  continuous_iff_continuousAt.mpr fun t => (s.speed t).continuousAt

theorem Orbit.speed_continuous (s : Orbit K) : Continuous s.v :=
  continuous_iff_continuousAt.mpr fun t => (s.force t).continuousAt

theorem Orbit.allowed (s : Orbit K) (t : ℝ) {y : ℝ}
    (hy : 0 ≤ y) (hu : y ≤ s.u t) : 0 ≤ budget K y := by
  obtain ⟨r,rfl⟩ := intermediate_value_univ 0 t s.continuous
    (show y ∈ Set.Icc (s.u 0) (s.u t) from ⟨s.flat.symm ▸ hy,hu⟩)
  exact (sq_nonneg _).trans_eq (s.energy r)

/-- The component of admissible displacements containing zero has no
negative points. This holds for positive and negative times alike. -/
theorem Orbit.nonnegative (s : Orbit K) (hK : 0 < K) (t : ℝ) : 0 ≤ s.u t := by
  by_contra! h
  let a := max (s.u t) (-(pi/6))
  have ha : a < 0 := max_lt h (by linarith [Real.pi_pos])
  have hd := before_zero (le_max_right (s.u t) (-(pi/6))) ha
  obtain ⟨r,hr⟩ := intermediate_value_univ t 0 s.continuous
    (show a ∈ Set.Icc (s.u t) (s.u 0) from ⟨le_max_left _ _,by rw [s.flat]; exact ha.le⟩)
  have he := s.energy r
  rw [hr] at he
  nlinarith [mul_neg_of_pos_of_neg hK hd,sq_nonneg (s.v r),sq_nonneg a]

theorem budget_scale (hK : 0 < K) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ pi) :
    (x/y)^2 * budget K y < budget K x := by
  have hp := hx.trans hxy
  have h := shape hp hy (div_pos hx hp) ((div_lt_one hp).mpr hxy)
  rw [div_mul_cancel₀ _ hp.ne'] at h
  have he : (x/y)^2 * y^2 = x^2 := by rw [← mul_pow,div_mul_cancel₀ _ hp.ne']
  unfold budget
  linarith [mul_lt_mul_of_pos_left h hK]

theorem Orbit.barrier (s : Orbit K) (hK : 0 < K) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ pi) (hb : budget K r ≤ 0) (t : ℝ) : s.u t ≤ r := by
  by_contra! ht
  rcases hr'.eq_or_lt with rfl | hl
  · let a := min (s.u t) (2*pi)
    have ha : pi < a := lt_min ht (by linarith)
    have he := s.allowed t (hr.trans ha).le (min_le_left (s.u t) (2*pi))
    have hd := after_pi ha.le (min_le_right (s.u t) (2*pi))
    unfold budget at hb he
    nlinarith [mul_le_mul_of_nonneg_left hd hK.le]
  · let a := min (s.u t) pi
    have ha : r < a := lt_min ht hl
    have he := s.allowed t (hr.trans ha).le (min_le_left (s.u t) pi)
    have hc := budget_scale hK hr ha (min_le_right (s.u t) pi)
    exact (not_lt.mpr hb) ((mul_nonneg (sq_nonneg _) he).trans_lt hc)

end SeedCore.V5.Twist
