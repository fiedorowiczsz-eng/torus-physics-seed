import SeedCore.V5.Green.B8UniformEnergy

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
Uniform control of A without assuming a gauge condition. Linear growth in
time is retained, since the free longitudinal mode is not oscillatory.
-/

theorem increment_step (p : Y) (t : ℝ) (u : EM) {B : ℝ}
    (h : ‖transport p u‖ ≤ B) (h' : ‖transport p (mStep p t u)‖ ≤ B) :
    ‖(mStep p t u).1‖ ≤ ‖u.1‖ + |t| * B := by
  have he : ‖u.2‖ ≤ B := (norm_fst_le (transport p u)).trans h
  have hf : ‖mE p t u‖ ≤ B := (norm_fst_le (transport p (mStep p t u))).trans h'
  change ‖u.1 - (t/2) • u.2 - (t/2) • mE p t u‖ ≤ _
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_two' ℝ)]
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg t),
    mul_le_mul_of_nonneg_left hf (abs_nonneg t)]

variable {c t T : ℝ} {N n : ℕ}

theorem potential_grid (h : CFL c N t) (k : K) (u : EM) (hn : (n:ℝ)*|t| ≤ T) :
    ‖((mStep (sim N k) t)^[n] (average N k u)).1‖ ≤ ‖u.1‖ + T * budget c k u := by
  have hv : 0 ≤ budget c k u := Real.sqrt_nonneg _
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right hn hv) _)
  clear hn
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,add_zero]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
      (edge_le _ _ _ a).trans (norm_le_pi_norm _ a)
  | succ n ih =>
    have he := stable_norm h k u (n+1)
    rw [Function.iterate_succ_apply'] at he ⊢
    refine (increment_step _ _ _ (stable_norm h k u n) he).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,← add_assoc]
    exact add_le_add_left ih _

theorem potential_limit (hc : 3*c^2 < 1) (k : K) (u : EM) (ht : |t| ≤ T) :
    ‖(flow (mGen (freq k)) t u).1‖ ≤ ‖u.1‖ + T * budget c k u := by
  let p := freq k
  let f := fun s => (flow (mGen p) s u).1
  let g := fun s => -(flow (mGen p) s u).2
  have hd (s : ℝ) : HasDerivAt f (g s) s := deriv_left (flow_deriv (mGen p) s u)
  have he : ‖f t - f 0‖ ≤ |t| * budget c k u := by
    refine increment hd _ fun s _ => ?_
    unfold g
    rw [norm_neg]
    exact (norm_fst_le (transport p _)).trans (limit_stable hc k u s)
  have hz : f 0 = u.1 := by simp [f, flow_zero]
  rw [hz] at he
  refine (norm_le_norm_sub_add (f t) u.1).trans ?_
  rw [add_comm]
  exact add_le_add_right (he.trans (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))) _

theorem budget_bound (hc : 3*c^2 < 1) (k : K) (u : EM) :
    budget c k u ≤ Real.sqrt (6/(1-3*c^2)) * ‖transport (freq k) u‖ := by
  have h := sub_pos.mpr hc
  rw [← Real.sqrt_sq (norm_nonneg (transport (freq k) u)),
    ← Real.sqrt_mul (by positivity : 0 ≤ 6/(1-3*c^2)),div_mul_eq_mul_div]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (ebNorm_bounds _).2 (sub_pos.mpr hc).le)

end SeedCore.V5.B8Energy
