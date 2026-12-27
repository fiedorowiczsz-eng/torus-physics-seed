import SeedCore.V5.Green.B8FrequencyCost

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

theorem sinc_discrepancy (x : ℝ) : |Real.sinc x - 1| ≤ x^2/6 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx,div_sub_one hx,abs_div,abs_sub_comm,
    div_le_iff₀ (abs_pos.mpr hx)]
  exact (Real.abs_sub_sin_le _).trans_eq (by rw [← sq_abs x]; ring)

theorem weight_error (N : ℕ) (k : K) (a : Fin 3) :
    |weight N k a - 1| ≤ ‖freq k‖^2 / 24 * meshH N^2 := by
  refine (sinc_discrepancy _).trans ?_
  rw [angle,show (meshH N * freq k a / 2)^2 / 6 = (freq k a)^2 / 24 * meshH N^2 by ring]
  rw [← sq_abs (freq k a)]
  gcongr
  exact freq_abs _ _

theorem scalar_error {N : ℕ} {k : K} {s : ℝ} (m r : ℝ) (v : ℂ)
    (hs : |s-1| ≤ 2*(‖freq k‖^2/24 * meshH N^2)) :
    ‖s • v - v‖ ≤ bandCost m r k ^3 * spatial r N * ‖v‖ := by
  rw [show s • v - v = (s-1) • v by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (hs.trans ?_) (norm_nonneg _)
  rw [← mul_assoc]
  have := zero_le_one.trans (cost_one m r k)
  exact mul_le_mul (by linarith [(cost_pow m r k).1,sq_nonneg ‖freq k‖])
    (spatial_le _ _) (sq_nonneg _) (by positivity)

theorem edge_error (m r : ℝ) (N : ℕ) (k : K) (v : Pol) :
    ‖edge N k v - v‖ ≤ bandCost m r k ^3 * spatial r N * ‖v‖ := by
  have := zero_le_one.trans (cost_one m r k)
  have := spatial_nonneg r N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (by positivity))
  apply scalar_error m r
  linarith [weight_error N k a,abs_nonneg (weight N k a - 1)]

theorem face_error (m r : ℝ) (N : ℕ) (k : K) (v : Pol) :
    ‖face N k v - v‖ ≤ bandCost m r k ^3 * spatial r N * ‖v‖ := by
  have := zero_le_one.trans (cost_one m r k)
  have := spatial_nonneg r N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (by positivity))
  apply scalar_error m r
  let u := weight N k (a+1)
  let w := weight N k (a+2)
  change |u*w-1| ≤ _
  rw [show u*w-1 = u*(w-1) + (u-1) by ring,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (weight_error _ _ _))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le _ _ _)).trans (weight_error _ _ _)

theorem transport_error (m r : ℝ) (N : ℕ) (k : K) (v : EM) :
    ‖transport (sim N k) (average N k v) - transport (freq k) v‖ ≤
      bandCost m r k ^3 * spatial r N * ‖transport (freq k) v‖ := by
  rw [average_transport, transport_apply, Prod.norm_def,Prod.norm_def,
    mul_max_of_nonneg]
  · exact max_le_max (face_error _ _ _ _ _) (face_error _ _ _ _ _)
  have := zero_le_one.trans (cost_one m r k)
  have := spatial_nonneg r N
  positivity

end SeedCore.V5.B8Energy
