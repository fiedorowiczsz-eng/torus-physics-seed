import SeedCore.V5.Green.B8ModeBounds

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

def diagonal (p : ℝ) : Y := fun _ => p
def polar (a : ℝ) : Pol := ![(a:ℂ), -(a:ℂ), 0]
def pair (a e : ℝ) : EM := (polar a,polar e)

theorem polar_norm (a : ℝ) : ‖polar a‖ = |a| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    fin_cases i <;> simp [polar,Real.norm_eq_abs]
  · simpa [polar,Real.norm_eq_abs] using norm_le_pi_norm (polar a) (0 : Fin 3)

theorem polar_real (a : ℝ) : star (polar a) = polar a := by
  funext i
  fin_cases i <;> simp [polar]

theorem polar_diff (a e t : ℝ) : polar a - t • polar e = polar (a-t*e) := by
  funext i
  fin_cases i <;> simp [polar,Complex.real_smul]
  ring

theorem polar_sum (a e t : ℝ) : polar a + t • polar e = polar (a+t*e) := by
  funext i
  fin_cases i <;> simp [polar,Complex.real_smul]
  ring

theorem polar_curl (p a : ℝ) : curlSq (diagonal p) (polar a) = polar (3*p^2*a) := by
  funext i
  fin_cases i <;> norm_num [curlSq,diagonal,polar,Fin.sum_univ_three] <;> ring

def kick (p t a e : ℝ) := e + t * (3*p^2*(a - t/2*e))
def drift (p t a e : ℝ) := a - t/2*e - t/2*kick p t a e

theorem polar_step (p t a e : ℝ) :
    mStep (diagonal p) t (pair a e) = pair (drift p t a e) (kick p t a e) := by
  simp only [mStep,mE,mHalf,pair,polar_diff,polar_curl,polar_sum,drift,kick]

theorem polar_closed (p t a e : ℝ) (n : ℕ) :
    ∃ b u : ℝ, (mStep (diagonal p) t)^[n] (pair a e) = pair b u := by
  induction n with
  | zero => exact ⟨a,e,rfl⟩
  | succ n ih =>
    obtain ⟨b,u,he⟩ := ih
    rw [Function.iterate_succ_apply',he]
    exact ⟨_,_,polar_step _ _ _ _⟩

def electric (p t a : ℝ) (n : ℕ) :=
  (((mStep (diagonal p) t)^[n] (pair a 0)).2 0).re

theorem electric_second (p t a : ℝ) (n : ℕ) :
    electric p t a (n+2) =
      (2-3*(t*p)^2) * electric p t a (n+1) - electric p t a n := by
  obtain ⟨b,u,he⟩ := polar_closed p t a 0 n
  unfold electric
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',he,polar_step,polar_step]
  change kick p t (drift p t b u) (kick p t b u) = (2-3*(t*p)^2)*kick p t b u - u
  unfold drift kick
  ring

end EdgeCFL
end SeedCore.V5.B8Energy
