import SeedCore.V5.Green.B8ExactPotential
import SeedCore.V5.Green.B8ModeOrder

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


def polynomial (T : ℝ) := (1+T)*(orderCost T + 2)

variable {c t T : ℝ} {N n : ℕ}

theorem order_le (ht : 0 ≤ T) : orderCost T ≤ polynomial T := by
  unfold polynomial orderCost
  nlinarith

theorem initial_cost (m r c t : ℝ) (N : ℕ) (k : K) (u : Initial) :
    ‖(gridAt m r N k u t 0).2.1 - (exactAt m k u (0*t)).2.1‖ ≤
      scaleError m r c N k u t := by
  change ‖edge N k u.2.1 - (flow (mGen (freq k)) (0*t) u.2).1‖ ≤ _
  rw [zero_mul,flow_zero]
  have hg := zero_le_one.trans (cost_one m r k)
  refine (edge_error m r N k u.2.1).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (pow_nonneg hg _)) (mass_a _ _ _) (norm_nonneg _)
      (mul_nonneg (pow_nonneg hg _) (loss_nonneg _ _ _))

theorem time_local (m r c t : ℝ) (N : ℕ) (k : K) (u : Initial) :
    2 * |t|^3 * (bandCost m r k ^2 * mass c k u) ≤
      2 * |t| * scaleError m r c N k u t := by
  have hh := cost_one m r k
  have hm := mass_nonneg c k u
  have hg := zero_le_one.trans hh
  have h : bandCost m r k ^2 ≤ bandCost m r k ^3 :=
    pow_le_pow_right₀ hh (by decide)
  rw [scaleError,show 2 * |t|^3 * (bandCost m r k ^2 * mass c k u) =
    2 * |t| * (bandCost m r k ^2 * t^2 * mass c k u) by rw [← sq_abs t]; ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul h
    (le_add_of_nonneg_left (spatial_nonneg _ _)) (sq_nonneg _) (by positivity)) hm)
      (by positivity)

theorem electric_error (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (m r : ℝ) (k : K) (u : Initial) :
    ‖(gridAt m r N k u t n).2.2.1 - (exactAt m k u (n*t)).2.2.1‖ ≤
      orderCost T * scaleError m r c N k u t :=
  (norm_fst_le ((gridAt m r N k u t n).2.2 -
    (exactAt m k u (n*t)).2.2)).trans (eb_order h hn m r k u)

theorem update_potential (m r t : ℝ) (N n : ℕ) (k : K) (u : Initial) :
    (gridAt m r N k u t (n+1)).2.1 =
      (gridAt m r N k u t n).2.1 - (t/2) •
        ((gridAt m r N k u t n).2.2.1 + (gridAt m r N k u t (n+1)).2.2.1) := by
  dsimp only [gridAt,gridState,observe,transport_apply]
  rw [Function.iterate_succ_apply',smul_add,← sub_sub]
  rfl

theorem a_order (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (m r : ℝ) (k : K) (u : Initial) :
    ‖(gridAt m r N k u t n).2.1 - (exactAt m k u (n*t)).2.1‖ ≤
      (1+n * |t| * (orderCost T + 2)) * scaleError m r c N k u t := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,add_zero,one_mul] using initial_cost m r c t N k u
  | succ n ih =>
    have hn' : (n:ℝ) * |t| ≤ T := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ n)) (abs_nonneg t)).trans hn
    have hz := local_potential h.2.1 m r k u (n*t) t
    dsimp only at hz
    rw [show (n:ℝ)*t+t = ((n+1:ℕ):ℝ)*t by push_cast; ring] at hz
    rw [update_potential]
    refine (update_error _ _ _ _ _ _ _ (ih hn') (electric_error h hn' m r k u)
      (electric_error h hn m r k u) (hz.trans (time_local m r c t N k u))).trans_eq ?_
    push_cast
    ring

theorem single_order (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (m r : ℝ) (k : K) (u : Initial) :
    ‖gridAt m r N k u t n - exactAt m k u (n*t)‖ ≤
      polynomial T * scaleError m r c N k u t := by
  have ht := (abs_nonneg _).trans (clock hn)
  have he := scale_nonneg m r c N k u t
  have hk := mul_le_mul_of_nonneg_right (order_le ht) he
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le ((spin_order h hn m r k u).trans hk)
    (max_le ((a_order h hn m r k u).trans ?_) ((eb_order h hn m r k u).trans hk))
  apply mul_le_mul_of_nonneg_right _ he
  have hh := order_ge ht
  rw [polynomial,add_mul,one_mul]
  exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right hn (by linarith))

end SeedCore.V5.B8Energy
