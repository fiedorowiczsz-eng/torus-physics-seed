import SeedCore.V5.Green.B8StrongFields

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
Chord estimates which are uniform in the initial time. The affine
longitudinal part of A does not contribute to the curvature.
-/
theorem linear_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f u v : ℝ → E} (hf : ∀ s, HasDerivAt f (u s) s)
    (hu : ∀ s, HasDerivAt u (v s) s)
    {M : ℝ} (hv : ∀ s, ‖v s‖ ≤ M) (t : ℝ) :
    dist (f t) (f 0 + t • u 0) ≤ t^2 * M := by
  have hm := (norm_nonneg _).trans (hv 0)
  have he (s : ℝ) : ‖u s - u 0‖ ≤ |s| * M := increment hu s (fun a _ => hv a)
  let r := fun s : ℝ => f s - (f 0 + s • u 0)
  have hr (s : ℝ) : HasDerivAt r (u s - u 0) s := by
    simpa only [one_smul] using! (hf s).fun_sub
      (((hasDerivAt_id' s).smul_const (u 0)).const_add (f 0))
  have H := increment hr t (C := |t| * M) fun a ha =>
    (he a).trans (mul_le_mul_of_nonneg_right ha hm)
  rw [show r 0 = 0 by simp [r],sub_zero,← mul_assoc,← pow_two,sq_abs] at H
  rw [dist_eq_norm]
  exact H

theorem affine_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f u v : ℝ → E} (hf : ∀ s, HasDerivAt f (u s) s) (hu : ∀ s, HasDerivAt u (v s) s)
    {M : ℝ} (hv : ∀ s, ‖v s‖ ≤ M) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (t : ℝ) :
    dist (blend a (f 0) (f t)) (f (a*t)) ≤ 2*t^2*M := by
  have hm := (norm_nonneg _).trans (hv 0)
  have hg := blend_dist ha ha' (x := f 0) (a := f 0) (by rw [dist_self]; positivity)
    (linear_estimate hf hu hv t)
  rw [blend_linear] at hg
  have hd := linear_estimate hf hu hv (a*t)
  rw [dist_comm,mul_pow] at hd
  refine (dist_triangle _ _ _).trans ((add_le_add hg hd).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_right
    (pow_le_one₀ ha ha' (n := 2)) (show 0 ≤ t^2*M by positivity)]

theorem group_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (G : E →L[ℂ] E) (x : E) {M g a : ℝ} (hg : ‖G‖ ≤ g)
    (hb : ∀ s, ‖flow G s x‖ ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1) (s t : ℝ) :
    dist (blend a (flow G s x) (flow G (s+t) x)) (flow G (s+a*t) x) ≤ 2*t^2*(g^2*M) := by
  let y := flow G s x
  have h (u : ℝ) : HasDerivAt (fun v => flow G v y) (G (flow G u y)) u :=
    flow_deriv _ _ _
  have h' (u : ℝ) : HasDerivAt (fun v => G (flow G v y)) (G (G (flow G u y))) u :=
    (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (h u)
  have pos := (norm_nonneg _).trans hg
  have hop (v : E) : ‖G v‖ ≤ g * ‖v‖ :=
    (G.le_opNorm _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hh (u : ℝ) : ‖G (G (flow G u y))‖ ≤ g^2*M := by
    rw [pow_two,mul_assoc]
    exact (hop _).trans (mul_le_mul_of_nonneg_left ((hop _).trans
      (mul_le_mul_of_nonneg_left (by unfold y; rw [flow_shift]; exact hb _) pos)) pos)
  have he := affine_estimate h h' hh ha ha' t
  rw [flow_zero] at he
  unfold y at he
  rw [flow_shift,flow_shift,add_comm t s,add_comm (a*t) s] at he
  exact he

theorem continuous_spin_cost (m r : ℝ) (k : K) :
    ‖dGen m (freq k)‖ ≤ bandCost m r k := by
  refine (d_op_bound _ _).trans (le_trans ?_ (cost_ge _ _ _))
  rw [Fin.sum_univ_three]
  linarith only [freq_abs k 0,freq_abs k 1,freq_abs k 2,
    mul_nonneg (abs_nonneg r) (norm_nonneg (freq k))]

theorem potential_chord (p : Y) (v : EM) (d : ℝ) {a g M : ℝ}
    (hg : ‖ebGen p‖ ≤ g) (hm : ∀ s, ‖transport p (flow (mGen p) s v)‖ ≤ M)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    dist (blend a v.1 (flow (mGen p) d v).1) (flow (mGen p) (a*d) v).1 ≤
      2*d^2*(g*M) := by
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
  have hb (s : ℝ) : ‖-(G (F s)).1‖ ≤ g*M := by
    rw [norm_neg]
    exact (norm_fst_le _).trans ((G.le_opNorm _).trans (mul_le_mul hg
      (by rw [he]; exact hm s) (norm_nonneg _) ((norm_nonneg _).trans hg)))
  have hz := affine_estimate hu hv hb ha ha' d
  simpa only [A,R,flow_zero] using hz

end SeedCore.V5.B8Energy
