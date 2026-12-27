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
Frequency-wise energy estimates. The physical magnetic amplitude has an
additional unit factor i. Working with p × A leaves the norm unchanged.
-/
def power (u : Pol) := ∑ a, ‖u a‖^2

def pairing (u v : Pol) := ∑ a, ⟪u a, v a⟫

theorem power_nonneg (u : Pol) : 0 ≤ power u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem power_shift (u v : Pol) (s : ℝ) :
    power (u - s • v) = power u - 2*s*pairing u v + s^2*power v := by
  simp only [power,pairing,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.sub_apply,Pi.smul_apply,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem skew (p : Y) (u v : Pol) : pairing u (rotor p v) = -pairing v (rotor p u) :=
  eq_neg_of_add_eq_zero_left (rotor_skew _ _ _)

theorem power_cross (p : Y) (u : Pol) :
    power (rotor p u) + ‖∑ a, p a • u a‖^2 = waveSq p * power u := by
  simp only [power,waveSq,Fin.sum_univ_three,rotor_apply,Complex.real_smul,
    Complex.sq_norm,Complex.normSq_apply,Fin.add_def]
  norm_num
  ring

theorem cross_bound (p : Y) (u : Pol) :
    power (rotor p u) ≤ waveSq p * power u :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (power_cross p u).le

def field (p : Y) (x : EM) := ebNorm (transport p x)

def shadow (p : Y) (t : ℝ) (x : EM) :=
  field p x - (t/2)^2 * power (rotor p x.2)

theorem shadow_conjugate (p : Y) (t : ℝ) (e b : Pol) :
    power e + power (b - t • rotor p e) - t^2 * power (rotor p e) =
      power e + power b - 2*t*pairing b (rotor p e) := by
  rw [power_shift]
  ring

theorem shadow_kick (p : Y) (t : ℝ) (b e : Pol) :
    let f := e - t • rotor p b
    power f - t * pairing b (rotor p f) = power e + t * pairing b (rotor p e) := by
  intro f
  rw [skew p b f,skew p b e]
  have h : pairing f (rotor p b) = pairing e (rotor p b) - t * power (rotor p b) := by
    simp only [f,pairing,power,Finset.mul_sum,← Finset.sum_sub_distrib,Pi.sub_apply,Pi.smul_apply,
      inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [h,show power f = _ from power_shift _ _ _]
  ring

theorem rotor_scale (p : Y) (s : ℝ) (u : Pol) :
    rotor p (s • u) = s • rotor p u :=
  ((rotor p).restrictScalars ℝ).map_smul _ _

theorem shadow_initial (p : Y) (t : ℝ) (x : EM) :
    shadow p t x = power x.2 + power (rotor p (mHalf t x)) +
      t * pairing (rotor p (mHalf t x)) (rotor p x.2) := by
  have he : x.1 = mHalf t x - (-(t/2)) • x.2 := by rw [mHalf,neg_smul,sub_neg_eq_add,sub_add_cancel]
  change power x.2 + power (rotor p x.1) - _ = _
  rw [he,map_sub,rotor_scale,power_shift]
  ring

theorem shadow_preserved (p : Y) (t : ℝ) (x : EM) :
    shadow p t (mStep p t x) = shadow p t x := by
  rw [shadow_initial p t x]
  let b := rotor p (mHalf t x)
  let f := mE p t x
  have hh : f = x.2 - t • rotor p b := by
    unfold f
    rw [mE,← rotor_square,smul_neg,sub_eq_add_neg]
  change power f + power (rotor p (mHalf t x - (t/2) • f)) - (t/2)^2 * power (rotor p f) =
    power x.2 + power b + t * pairing b (rotor p x.2)
  rw [map_sub,rotor_scale,shadow_conjugate,hh]
  dsimp only [b]
  linarith only [shadow_kick p t (rotor p (mHalf t x)) x.2]

end SeedCore.V5.B8Energy
