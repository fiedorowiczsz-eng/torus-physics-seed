import SeedCore.V5.Green.B8Transport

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
Remainder in recovering the potential from adjacent electric readings.
The derivative bounds are needed on the exact solution only.
-/

theorem trapezoid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f u v w : ℝ → E} (hf : ∀ s, HasDerivAt f (u s) s)
    (hu : ∀ s, HasDerivAt u (v s) s) (hv : ∀ s, HasDerivAt v (w s) s)
    {M : ℝ} (hw : ∀ s, ‖w s‖ ≤ M) (t : ℝ) :
    ‖f t - (f 0 + (t/2) • (u 0 + u t))‖ ≤ 2 * |t|^3 * M := by
  have hm := (norm_nonneg _).trans (hw 0)
  have he (s : ℝ) : ‖v s - v 0‖ ≤ |s| * M := increment hv s (fun a _ => hw a)
  let r := fun s : ℝ => u s - (u 0 + s • v 0)
  have hr (s : ℝ) : HasDerivAt r (v s - v 0) s := by
    simpa only [one_smul] using! (hu s).fun_sub
      (((hasDerivAt_id' s).smul_const (v 0)).const_add (u 0))
  have hrb (s : ℝ) : ‖r s‖ ≤ |s|^2 * M := by
    have H := increment hr s (C := |s| * M) fun a ha =>
      (he a).trans (mul_le_mul_of_nonneg_right ha hm)
    rwa [show r 0 = 0 by simp [r],sub_zero,← mul_assoc,← pow_two] at H
  let R := fun s : ℝ => f s - (f 0 + s • u 0 + (s^2/2) • v 0)
  have hd (s : ℝ) : HasDerivAt R (r s) s := by
    have hs : HasDerivAt (fun x : ℝ => x^2/2) s s :=
      (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by norm_num)
    simpa only [one_smul,r] using! (hf s).fun_sub
      ((((hasDerivAt_id' s).smul_const (u 0)).const_add (f 0)).fun_add (hs.smul_const (v 0)))
  have hb := increment hd t (C := |t|^2*M) fun a ha => (hrb a).trans (by gcongr)
  rw [show R 0 = 0 by simp [R],sub_zero] at hb
  rw [show f t - (f 0 + (t/2) • (u 0 + u t)) = R t - (t/2) • r t by unfold R r; module]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_two' ℝ)]
  refine (add_le_add hb (mul_le_mul_of_nonneg_left (hrb t) (by positivity))).trans ?_
  nlinarith only [show 0 ≤ |t|^3 * M by positivity]

theorem update_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x a b y u v z : E) {t A B C : ℝ}
    (hx : ‖x - y‖ ≤ A) (ha : ‖a - u‖ ≤ B) (hb : ‖b - v‖ ≤ B)
    (hz : ‖z - (y - (t/2) • (u+v))‖ ≤ C) :
    ‖x - (t/2) • (a+b) - z‖ ≤ A + |t| * B + C := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y - (t/2) • (u+v)) _).trans
  rw [norm_sub_rev (y - _)]
  refine add_le_add ?_ hz
  rw [sub_sub_sub_comm,← smul_sub,add_sub_add_comm]
  refine (norm_sub_le _ _).trans (add_le_add hx ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_two' ℝ)]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ha hb))
    (by positivity)).trans_eq (by ring)

end SeedCore.V5.B8Energy
