import SeedCore.V5.Green.B8Projected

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
Conjugate real fields. Only the two electromagnetic components are
constrained. The spinor is arbitrary and complex.
-/
def RealData (w : Data3) := ∀ k, (w (-k)).2 = star (w k).2

theorem angle_neg (N : ℕ) (k : K) (a : Fin 3) : angle N (-k) a = -angle N k a := by
  simp [angle,freq]

theorem sim_neg (N : ℕ) (k : K) : sim N (-k) = -sim N k := by
  funext a
  rw [sim,angle_neg,neg_div,Real.sin_neg,mul_neg,neg_div,Pi.neg_apply]
  rfl

theorem weight_neg (N : ℕ) (k : K) (a : Fin 3) : weight N (-k) a = weight N k a := by
  rw [weight,angle_neg,neg_div,Real.sinc_neg]
  rfl

theorem average_star (N : ℕ) (k : K) (v : EM) :
    average N (-k) (star v) = star (average N k v) := by
  apply Prod.ext <;> funext a <;>
    simp [average,face,edge,weight_neg]

theorem curl_star (p : Y) (v : Pol) : curlSq (-p) (star v) = star (curlSq p v) := by
  funext a
  simp only [curlSq,Pi.star_apply,Pi.neg_apply,Complex.ofReal_neg,star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [star_mul,star_sub,Complex.star_def,Complex.conj_ofReal]
  ring

theorem step_star (p : Y) (t : ℝ) (u : EM) : mStep (-p) t (star u) = star (mStep p t u) := by
  have he : mHalf t (star u) = star (mHalf t u) := by simp [mHalf]
  have hf : mE (-p) t (star u) = star (mE p t u) := by
    rw [mE,he,curl_star]
    simp [mE]
  apply Prod.ext <;> simp only [mStep,he,hf] <;> simp

theorem real_grid {w : Data3} (hw : RealData w) (m r : ℝ) (N : ℕ) (t : ℝ) (n : ℕ) :
    RealData (fun k => gridState m r N k (w k) t n) := by
  intro k
  dsimp only [gridState]
  rw [sim_neg,hw k,average_star]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,step_star]

theorem longitudinal_step (p : Y) (t : ℝ) (v : EM) :
    longitudinal p (mStep p t v).2 = longitudinal p v.2 := by
  change longitudinal p (v.2 + t • curlSq p (mHalf t v)) = _
  have he := longitudinal_curl p (mHalf t v)
  simp only [longitudinal,Pi.add_apply,Pi.smul_apply,Complex.real_smul,mul_add,
    mul_left_comm _ (t:ℂ),Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show ∑ a, (p a:ℂ) * curlSq p (mHalf t v) a = 0 from he,mul_zero,add_zero]

theorem magnetic_div (p : Y) (v : Pol) : longitudinal p (rotor p v) = 0 := by
  simp only [longitudinal,rotor_apply,Complex.real_smul,Fin.sum_univ_three,Fin.add_def]
  norm_num
  ring

theorem electric_div (m r : ℝ) (N : ℕ) (w : Data3) (t : ℝ) (n : ℕ) (k : K) :
    longitudinal (sim N k) (gridAt m r N k (w k) t n).2.2.1 =
      ((∏ a, weight N k a : ℝ) : ℂ) * longitudinal (freq k) (w k).2.2 := by
  dsimp only [gridAt,gridState,observe,transport_apply]
  induction n with
  | zero => exact divergence_face N k _
  | succ n ih => rw [Function.iterate_succ_apply',longitudinal_step,ih]

end SeedCore.V5.B8Energy
