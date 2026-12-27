import SeedCore.V5.Green.B8Trapezoid
import SeedCore.V5.Green.B8ModeBounds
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

variable {c t : ℝ}

theorem exact_trapezoid (p : Y) (v : EM) (d : ℝ) {g M : ℝ}
    (hg : ‖ebGen p‖ ≤ g) (hm : ∀ s, ‖transport p (flow (mGen p) s v)‖ ≤ M) :
    let a := flow (mGen p) d v
    ‖a.1 - (v.1 - (d/2) • (v.2 + a.2))‖ ≤ 2 * |d|^3 * (g^2*M) := by
  intro a
  let R := mGen p
  let G := ebGen p
  let A := fun s => (flow R s v).1
  let F := fun s => flow G s (transport p v)
  have he (s : ℝ) : F s = transport p (flow R s v) := (field_flow p v s).symm
  have hf (s : ℝ) : HasDerivAt F (G (F s)) s := flow_deriv _ _ _
  have hu (s : ℝ) : HasDerivAt A (-(F s).1) s := by
    rw [he]
    exact deriv_left (flow_deriv R s v)
  have hv (s : ℝ) : HasDerivAt (fun t => -(F t).1) (-(G (F s)).1) s :=
    (deriv_left (hf s)).neg
  have hw (s : ℝ) : HasDerivAt (fun t => -(G (F t)).1) (-(G (G (F s))).1) s :=
    (deriv_left ((G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hf s))).neg
  have hb (s : ℝ) : ‖-(G (G (F s))).1‖ ≤ g^2*M := by
    have hh := (norm_nonneg _).trans hg
    have h (x : EM) : ‖G x‖ ≤ g * ‖x‖ :=
      (G.le_opNorm _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    rw [norm_neg,pow_two,mul_assoc]
    exact (norm_fst_le _).trans ((h _).trans (mul_le_mul_of_nonneg_left
      ((h _).trans (mul_le_mul_of_nonneg_left (by rw [he]; exact hm s) hh)) hh))
  have hz := trapezoid hu hv hw hb d
  rw [he,he,← neg_add,smul_neg,← sub_eq_add_neg] at hz
  simpa only [A,R,transport_apply,flow_zero] using hz

theorem continuum_cost (m r : ℝ) (k : K) :
    ‖ebGen (freq k)‖ ≤ bandCost m r k := by
  have hp := zero_le_one.trans (cost_one m r k)
  have h (v : Pol) : ‖rotor (freq k) v‖ ≤ bandCost m r k * ‖v‖ :=
    (rotor_bound _ v (freq_abs k)).trans (mul_le_mul_of_nonneg_right (cost_two _ _ _) (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ hp fun v => ?_
  rw [ebGen_apply,Prod.norm_def,max_le_iff,norm_neg,norm_neg]
  exact ⟨(h _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hp),
    (h _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) hp)⟩

theorem local_potential (hc : 3*c^2 < 1) (m r : ℝ) (k : K) (u : Initial) (s d : ℝ) :
    let a := exactAt m k u s
    let b := exactAt m k u (s+d)
    ‖b.2.1 - (a.2.1 - (d/2) • (a.2.2.1 + b.2.2.1))‖ ≤
      2 * |d|^3 * (bandCost m r k ^2 * mass c k u) := by
  intro a b
  have he := exact_trapezoid (freq k) (flow (mGen (freq k)) s u.2) d (continuum_cost m r k)
    (M := mass c k u) (fun v => by rw [flow_shift]; exact em_exact hc m k u (v+s))
  dsimp only at he
  rw [flow_shift,add_comm d s] at he
  exact he

end SeedCore.V5.B8Energy
