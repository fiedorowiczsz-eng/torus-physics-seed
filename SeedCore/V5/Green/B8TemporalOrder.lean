import SeedCore.V5.Green.B8InterpolationCost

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

open B8Green (KernelSpace ThreeTorus torusMeasure)
open B8Multiplier (F parseval)
open MeasureTheory UnitAddTorus

local instance measure_B8TemporalOrder : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8TemporalOrder : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


theorem exact_chord {c a : ℝ} (hc : 3*c^2 < 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (m r : ℝ) (k : K) (u : Initial) (s t : ℝ) :
    dist (blend a (exactAt m k u s) (exactAt m k u (s+t))) (exactAt m k u (s+a*t)) ≤
      2*t^2*(bandCost m r k ^2 * mass c k u) := by
  let g := bandCost m r k
  let M := mass c k u
  have hb (v : ℝ) : ‖flow (dGen m (freq k)) v u.1‖ ≤ M :=
    (spin_bound (dirac_norm _ _ _ _)).trans (mass_spin _ _ _)
  have he (v : ℝ) : ‖flow (ebGen (freq k)) v (transport (freq k) u.2)‖ ≤ M := by
    rw [← field_flow]
    exact em_exact hc m k u v
  have hs := group_estimate _ _ (continuous_spin_cost m r k) hb ha ha' s t
  have ht := group_estimate _ _ (continuum_cost m r k) he ha ha' s t
  have hp := potential_chord (freq k) (flow (mGen (freq k)) s u.2) t
    (continuum_cost m r k) (M := M)
    (fun z => by rw [flow_shift]; exact em_exact hc m k u _) ha ha'
  rw [flow_shift,flow_shift,add_comm t s,add_comm (a*t) s] at hp
  rw [Prod.dist_eq,Prod.dist_eq]
  refine max_le hs (max_le (hp.trans ?_) ?_)
  · have hh := cost_one m r k
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hh (by decide)) (mass_nonneg _ _ _)) (by positivity)
  simp only [blend,exactAt,observe,exactState,Prod.snd_add,Prod.smul_snd,field_flow]
  exact ht

theorem component_blend (q : Channel) (a : ℝ) (x y : Observed) :
    component q (blend a x y) = blend a (component q x) (component q y) := by
  cases q <;> simp [component,blend,Complex.real_smul]
  ring

theorem realize_blend {u v z : K → Observed} (hu : Energy u) (hv : Energy v) (hz : Energy z)
    (q : Channel) (a : ℝ) :
    HasSum (fun k => ‖component q (blend a (u k) (v k) - z k)‖ ^ 2)
      (‖blend a (realize hu q) (realize hv q) - realize hz q‖^2) := by
  have hf (x y : KernelSpace) :
      F (blend a x y) = blend a (F x) (F y) := by
    unfold blend
    have he (b : ℝ) (z : KernelSpace) : F (b • z) = b • F z :=
      F.toLinearEquiv.toLinearMap.map_smul_of_tower b z
    rw [map_add,he,he]
  have H := parseval (blend a (realize hu q) (realize hv q) - realize hz q)
  rw [map_sub,hf] at H
  simp_rw [component_sub,component_blend]
  simpa only [blend,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,
    Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,realize_coeff] using H

theorem exact_series {w : Data3} (hw : ThreeDerivatives w) {c a : ℝ} (hc : 3*c^2 < 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (m r s t : ℝ) (q : Channel) :
    ‖blend a (solution hw.finite m s q) (solution hw.finite m (s+t) q) -
      solution hw.finite m (s+a*t) q‖ ≤
    2 * (4+|m|+3*|r|)^3 * factor c * t^2 * Real.sqrt (∑' k, weight3 w k^2) := by
  let C := 2 * (4+|m|+3*|r|)^3 * factor c * t^2
  have hc' : 0 ≤ C := by unfold C factor; positivity
  have hh : Summable (fun k => weight3 w k^2) := hw
  change _ ≤ C * _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),← tsum_mul_left]
  refine hasSum_le ?_ (realize_blend _ _ _ q a) (hh.mul_left (C^2)).hasSum
  intro k
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (component_bound q _).trans ?_
  rw [← dist_eq_norm]
  refine (exact_chord hc ha ha' m r k (w k) s t).trans ?_
  have h := pow_le_pow_right₀ (cost_one m r k) (by decide : 2 ≤ 3)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (mass_nonneg c k (w k)))
    (by positivity : 0 ≤ 2 * t^2)).trans_eq ?_
  unfold C weight3 bandCost mass raw
  ring

end SeedCore.V5.B8Energy
