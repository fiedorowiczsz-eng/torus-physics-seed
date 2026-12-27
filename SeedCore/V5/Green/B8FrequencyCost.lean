import SeedCore.V5.Green.B8Sampling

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

/-!
Frequency weight. Its cube requires only three derivatives in a
Fourier estimate. The Wilson term retains its distinct factor |r| h.
-/

def bandCost (m r : ℝ) (k : K) := (4 + |m| + 3*|r|)*(1 + ‖freq k‖)
def spatial (r : ℝ) (N : ℕ) := meshH N^2 + |r| * meshH N
def loss (r : ℝ) (N : ℕ) (t : ℝ) := spatial r N + t^2

theorem cost_ge (m r : ℝ) (k : K) :
    1+|m| + 3*(1+|r|)*‖freq k‖ ≤ bandCost m r k := by
  unfold bandCost
  nlinarith [norm_nonneg (freq k),abs_nonneg r,abs_nonneg m]

theorem cost_one (m r : ℝ) (k : K) : 1 ≤ bandCost m r k := by
  refine le_trans ?_ (cost_ge _ _ _)
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem cost_two (m r : ℝ) (k : K) : 2*‖freq k‖ ≤ bandCost m r k := by
  refine le_trans ?_ (cost_ge _ _ _)
  nlinarith [norm_nonneg (freq k),abs_nonneg r,abs_nonneg m]

theorem cost_pow (m r : ℝ) (k : K) :
    2*‖freq k‖^2 ≤ bandCost m r k ^3 ∧ ‖freq k‖^3 ≤ bandCost m r k ^3 := by
  have hh := cost_one m r k
  have he := cost_two m r k
  have hn := norm_nonneg (freq k)
  constructor
  · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*‖freq k‖) he 2
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (bandCost m r k))]
  exact pow_le_pow_left₀ hn (by linarith) _

theorem spatial_nonneg (r : ℝ) (N : ℕ) : 0 ≤ spatial r N := by
  have := hpos N
  unfold spatial
  positivity

theorem spatial_le (r : ℝ) (N : ℕ) : meshH N^2 ≤ spatial r N :=
  le_add_of_nonneg_right (mul_nonneg (abs_nonneg r) (hpos _).le)

theorem freq_abs (k : K) (a : Fin 3) : |freq k a| ≤ ‖freq k‖ := norm_le_pi_norm _ _

theorem sid_le (N : ℕ) (k : K) (a : Fin 3) : |sid N k a| ≤ ‖freq k‖ := by
  rw [sid,abs_div,abs_of_pos (hpos _),div_le_iff₀ (hpos _)]
  refine Real.abs_sin_le_abs.trans ?_
  rw [angle,abs_mul,abs_of_pos (hpos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (freq_abs _ _) (hpos _).le

theorem mass_le (m r : ℝ) (N : ℕ) (k : K) :
    |massN m r N k| ≤ |m| + |r| * (3*‖freq k‖) := by
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_div,abs_mul,abs_of_pos (hpos N),div_le_iff₀ (hpos N),mul_assoc |r|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (a : Fin 3) : |1-Real.cos (angle N k a)| ≤ meshH N * ‖freq k‖ := by
    have hc := Real.abs_cos_sub_cos_le 0 (angle N k a)
    rw [Real.cos_zero,zero_sub,abs_neg,angle,abs_mul,abs_of_pos (hpos _)] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (freq_abs _ _) (hpos _).le)
  rw [Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2]

theorem dirac_op (m r : ℝ) (N : ℕ) (k : K) : ‖dMode m r N k‖ ≤ bandCost m r k := by
  refine (d_op_bound _ _).trans (le_trans ?_ (cost_ge _ _ _))
  rw [Fin.sum_univ_three]
  linarith only [mass_le m r N k,sid_le N k 0,sid_le N k 1,sid_le N k 2]

theorem dirac_delta (m r : ℝ) (N : ℕ) (k : K) :
    ‖dMode m r N k - dGen m (freq k)‖ ≤ bandCost m r k ^3 * spatial r N := by
  have h₃ : DSkinErr k ≤ bandCost m r k ^3 := by
    rw [DSkinErr,Fin.sum_univ_three]
    have h (a : Fin 3) := pow_le_pow_left₀ (abs_nonneg _) (freq_abs k a) 3
    linarith [(cost_pow m r k).2,h 0,h 1,h 2,show 0 ≤ ‖freq k‖^3 by positivity]
  have h₂ : (∑ a, (freq k a)^2 / 2) ≤ bandCost m r k ^3 := by
    rw [Fin.sum_univ_three]
    have h (a : Fin 3) : freq k a ^ 2 ≤ ‖freq k‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (freq_abs k a) _
    linarith [(cost_pow m r k).1,h 0,h 1,h 2,sq_nonneg ‖freq k‖]
  refine (d_bound_split _ _ _ _).trans ?_
  rw [spatial,mul_add,DSwilsonErr,← mul_assoc, mul_comm (bandCost m r k ^3) |r|]
  exact add_le_add (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)) (hpos _).le)

theorem cross_cost (m r : ℝ) (N : ℕ) (k : K) (v : Pol) :
    ‖rotor (sim N k) v‖ ≤ bandCost m r k * ‖v‖ :=
  (rotor_bound _ v (fun a => (m_sim_abs _ _ a).trans (freq_abs _ _))).trans
    (mul_le_mul_of_nonneg_right (cost_two _ _ _) (norm_nonneg _))

theorem field_op (m r : ℝ) (N : ℕ) (k : K) :
    ‖ebGen (sim N k)‖ ≤ bandCost m r k := by
  have hp := zero_le_one.trans (cost_one m r k)
  refine ContinuousLinearMap.opNorm_le_bound _ hp fun v => ?_
  rw [ebGen_apply,Prod.norm_def,max_le_iff,norm_neg,norm_neg]
  exact ⟨(cross_cost _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hp),
    (cross_cost _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) hp)⟩

theorem field_delta (m r : ℝ) (N : ℕ) (k : K) :
    ‖ebGen (sim N k) - ebGen (freq k)‖ ≤ bandCost m r k ^3 * spatial r N := by
  refine (eb_perturb _ _ (m_sim_sub N k)).trans ?_
  rw [← mul_assoc]
  have := zero_le_one.trans (cost_one m r k)
  exact mul_le_mul (by linarith [(cost_pow m r k).2,show 0 ≤ ‖freq k‖^3 by positivity])
    (spatial_le _ _) (sq_nonneg _) (by positivity)

end SeedCore.V5.B8Energy
