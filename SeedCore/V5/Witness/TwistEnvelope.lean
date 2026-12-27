import SeedCore.V5.Witness.TwistThreshold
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

/-- First positive zero of the release term, fixed by the winding on ℤ/3. -/
def rim := 5*pi/3

theorem rim_gt : pi < rim := by unfold rim; linarith [Real.pi_pos]

theorem shifted (x : ℝ) : Real.sin (pitch+x) = Real.sin (x-4*pi/3) := by
  rw [show pitch+x = x-4*pi/3+2*pi by unfold pitch; ring,Real.sin_add_two_pi]

theorem drop_rim : drop rim = 0 := by
  rw [drop,shifted,show rim-4*pi/3 = pi/3 by unfold rim; ring,
    show pitch = pi - pi/3 by unfold pitch; ring,Real.sin_pi_sub,sub_self]

theorem tail_shape {x y : ℝ} (hx : pi ≤ x) (hxy : x < y) (hy : y ≤ rim) :
    drop y < drop x := by
  rw [drop,drop,sub_lt_sub_iff_left,shifted,shifted]
  unfold rim at hy
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith)

theorem release {x : ℝ} (hx : 0 < x) (he : x < rim) : 0 < drop x := by
  rcases lt_or_ge x pi with h|h
  · have hs := Real.sin_pos_of_pos_of_lt_pi hx h
    rw [drop_eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [start_sine])
      (sub_nonneg.mpr (Real.cos_le_one _))) (by linarith)
  · exact drop_rim ▸ tail_shape h he le_rfl

variable {K : ℝ}

theorem budget_tail (hK : 0 < K) {x y : ℝ} (hx : pi ≤ x) (hxy : x < y) (hy : y ≤ rim) :
    budget K y < budget K x := by
  unfold budget
  nlinarith [mul_lt_mul_of_pos_left (tail_shape hx hxy hy) hK,Real.pi_pos]

theorem Orbit.edge (s : Orbit K) (t : ℝ) : s.u t < rim := by
  have hr := Real.pi_pos.trans rim_gt
  by_contra! h
  have he := s.allowed t hr.le h
  rw [budget,drop_rim,mul_zero] at he
  nlinarith

theorem Orbit.exact_range (s : Orbit K) (hK : 0 < K) {r : ℝ} (hr : 0 < r) :
    (∃ t : ℝ, 0 < t ∧ r < |s.u t|) ↔ r < rim ∧ 2*r^2 < K * drop r := by
  rcases le_or_gt r pi with h|h
  · rw [s.crossing hK hr h,and_iff_right (h.trans_lt rim_gt)]
  constructor
  · rintro ⟨t,_,ht⟩
    rw [abs_of_nonneg (s.nonnegative hK t)] at ht
    have hc := (s.allowed t (hr.trans ht).le le_rfl).trans_lt
      (budget_tail hK h.le ht (s.edge t).le)
    unfold budget at hc
    exact ⟨ht.trans (s.edge t),by linarith⟩
  · rintro ⟨hrm,hb⟩
    have hp : 0 < budget K r := by unfold budget; linarith
    have hπ := hp.trans (budget_tail hK le_rfl h hrm.le)
    have hpos (x : ℝ) (hx : 0 < x) (hxr : x ≤ r) : 0 < budget K x := by
      rcases lt_or_ge x pi with hl|hl
      · exact (mul_pos (pow_pos (div_pos hx Real.pi_pos) 2) hπ).trans
          (budget_scale hK hx hl le_rfl)
      rcases hxr.eq_or_lt with rfl|hs
      · exact hp
      · exact hp.trans (budget_tail hK hl hs hrm.le)
    obtain ⟨t,ht,he⟩ := s.exceeds_of_positive hK hr hpos
    exact ⟨t,ht,he.trans_le (le_abs_self _)⟩

end SeedCore.V5.Twist
