import SeedCore.V5.Green.B8CornerWave
import SeedCore.V5.Green.B8CriticalClock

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

namespace EdgeCFL
open scoped Real

theorem electric_formula (p t a : ℝ) (n : ℕ) :
    electric p t a n = -(-1:ℝ)^n * response (3*(t*p)^2) n * (t*(3*p^2*a)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [response]
    change (0:ℝ) = _
    ring
  | one =>
    rw [response]
    unfold electric
    rw [Function.iterate_one,polar_step]
    change kick p t a 0 = _
    unfold kick
    ring
  | more n h₀ h₁ =>
    rw [electric_second,h₀,h₁,response,pow_succ,pow_succ]
    ring

theorem electric_lower {p t a : ℝ} {n : ℕ}
    (hr : (n:ℝ)/2 ≤ response (3*(t*p)^2) n) (hu : 1 ≤ t*p) (ha : 0 ≤ p*a) :
    ((n:ℝ)/2) * (3*(p*a)) ≤ |electric p t a n| := by
  rw [electric_formula,abs_mul,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (le_trans (by positivity) hr)]
  refine mul_le_mul hr ?_ (by positivity) (le_trans (by positivity) hr)
  refine le_trans ?_ (le_abs_self _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) ha]

theorem rotor_polar (p a : ℝ) : rotor (diagonal p) (polar a) =
    ![((p*a:ℝ):ℂ), ((p*a:ℝ):ℂ), ((-2*(p*a):ℝ):ℂ)] := by
  funext i
  fin_cases i <;> norm_num [rotor_apply,diagonal,polar,Fin.add_def,Complex.real_smul]
  ring

def packet (p s : ℝ) : Initial := (0,pair (s/p) 0)

theorem packet_norm {p : ℝ} (hp : 1 ≤ |p|) (s : ℝ) :
    ‖observe (diagonal p) (packet |p| s)‖ ≤ 2*|s| := by
  have hn : 0 < |p| := zero_lt_one.trans_le hp
  have he : |p*(s/|p|)| = |s| := by
    rw [abs_mul,abs_div,abs_abs,mul_div_cancel₀ _ hn.ne']
  have hs : abs (s / |p|) ≤ 2*|s| := by
    rw [abs_div,abs_abs]
    exact (div_le_self (abs_nonneg _) hp).trans (by linarith [abs_nonneg s])
  have hr : ‖rotor (diagonal p) (polar (s/|p|))‖ ≤ 2*|s| := by
    rw [rotor_polar,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · change ‖((p*(s/|p|):ℝ):ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,he]
      linarith [abs_nonneg s]
    · change ‖((p*(s/|p|):ℝ):ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,he]
      linarith [abs_nonneg s]
    · change ‖((-2*(p*(s/|p|)):ℝ):ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,he]
      norm_num
  simp only [observe,transport_apply,packet,pair,Prod.norm_def,polar_norm,norm_zero,abs_zero]
  exact max_le (by positivity) (max_le hs (max_le (by positivity) hr))

end EdgeCFL
end SeedCore.V5.B8Energy
