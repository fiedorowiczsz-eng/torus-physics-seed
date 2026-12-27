import SeedCore.V5.Green.B8StepError
import SeedCore.V5.Green.B8ModeBounds
import SeedCore.V5.Green.B8SamplingCost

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


def scaleError (m r c : ℝ) (N : ℕ) (k : K) (u : Initial) (t : ℝ) :=
  bandCost m r k ^3 * loss r N t * mass c k u

def orderCost (T : ℝ) := 3 + 12*T

theorem order_ge {T : ℝ} (ht : 0 ≤ T) : 1 ≤ orderCost T := by
  unfold orderCost
  linarith

theorem loss_nonneg (r : ℝ) (N : ℕ) (t : ℝ) : 0 ≤ loss r N t :=
  add_nonneg (spatial_nonneg _ _) (sq_nonneg _)

theorem scale_nonneg (m r c : ℝ) (N : ℕ) (k : K) (u : Initial) (t : ℝ) :
    0 ≤ scaleError m r c N k u t := mul_nonneg
  (mul_nonneg (pow_nonneg (zero_le_one.trans (cost_one _ _ _)) _) (loss_nonneg _ _ _))
  (mass_nonneg _ _ _)

theorem simplify_error (m r c : ℝ) (N : ℕ) (k : K) (u : Initial) (t : ℝ)
    {T : ℝ} (ht : 0 ≤ T) :
    (12*T*bandCost m r k ^3*t^2 + (3+9*T)*(bandCost m r k ^3 * spatial r N)) * mass c k u ≤
    orderCost T * scaleError m r c N k u t := by
  rw [orderCost,scaleError,loss,← mul_assoc (3 + 12*T)]
  refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg _ _ _)
  have := zero_le_one.trans (cost_one m r k)
  have := spatial_nonneg r N
  nlinarith only [show 0 ≤ bandCost m r k ^ 3 * t^2 by positivity,
    show 0 ≤ T * bandCost m r k ^3 * spatial r N by positivity]

variable {c t T : ℝ} {N n : ℕ}

theorem spin_order (_h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (m r : ℝ) (k : K) (u : Initial) :
    ‖(gridAt m r N k u t n).1 - (exactAt m k u (n*t)).1‖ ≤
      orderCost T * scaleError m r c N k u t := by
  have hc : StableGen (dGen m (freq k)) := fun s =>
    (dirac_exp_bound _ _ s).trans (by norm_num)
  have hd : StableGen (dMode m r N k) := fun s =>
    (dirac_exp_bound _ _ s).trans (by norm_num)
  have hf := (abs_nonneg _).trans (clock hn)
  have hx : ‖u.1‖ ≤ mass c k u := (norm_fst_le (observe (freq k) u)).trans (mass_base _ _ _)
  refine le_trans ?_ (simplify_error m r c N k u t hf)
  refine hc.compare hd (dirac_op m r N k) (dirac_delta m r N k)
    u.1 (fun i => (gridAt m r N k u t i).1) hx (spin_grid m r c t N k u) ?_ ?_ n hn
  · change ‖u.1 - u.1‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (dirac_delta _ _ _ _)) (mass_nonneg _ _ _)
  · intro i
    refine midpoint_remainder _ _ _ (dirac_op _ _ _ _) (spin_grid _ _ _ _ _ _ _ i)
      (spin_grid _ _ _ _ _ _ _ (i+1)) ?_
    change (dStep m r N k t)^[i+1] u.1 - (t/2) • dMode m r N k ((dStep m r N k t)^[i+1] u.1) = _
    rw [Function.iterate_succ_apply']
    exact d_midpoint _ _ _ _ _ _

theorem eb_order (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (m r : ℝ) (k : K) (u : Initial) :
    ‖(gridAt m r N k u t n).2.2 - (exactAt m k u (n*t)).2.2‖ ≤
      orderCost T * scaleError m r c N k u t := by
  have hc : StableGen (ebGen (freq k)) := eb_exp_bound _
  have hd : StableGen (ebGen (sim N k)) := eb_exp_bound _
  have hf := (abs_nonneg _).trans (clock hn)
  have hx := mass_eb c k u
  have hv := em_grid h m r k u
  change ‖_ - transport (freq k) (flow (mGen (freq k)) (n*t) u.2)‖ ≤ _
  rw [field_flow]
  refine le_trans ?_ (simplify_error m r c N k u t hf)
  refine hc.compare hd (field_op m r N k) (field_delta m r N k)
    _ (fun i => (gridAt m r N k u t i).2.2) hx hv ?_ ?_ n hn
  · exact (transport_error _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left hx ((norm_nonneg _).trans (field_delta _ _ _ _)))
  · intro i
    change ‖transport (sim N k) ((mStep (sim N k) t)^[i+1] (average N k u.2)) - _‖ ≤ _
    rw [Function.iterate_succ_apply']
    exact eb_remainder _ _ _ (zero_le_one.trans (cost_one _ _ _))
      (cross_cost _ _ _ _) (hv i)

end SeedCore.V5.B8Energy
