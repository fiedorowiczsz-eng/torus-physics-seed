import SeedCore.V5.Green.B8Timed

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

/-- The second-order propagator after removal of the alternating sign.
Here z = t²λ. At z = 4 it is exactly the tick number. -/
def response (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => (z-2)*response z (n+1) - response z n

theorem response_continuous (n : ℕ) : Continuous (fun z => response z n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [response,continuous_const]
  | one => simp [response,continuous_const]
  | more n h₀ h₁ =>
    simp only [response]
    fun_prop

theorem critical (n : ℕ) : response 4 n = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [response]
  | one => simp [response]
  | more n h₀ h₁ =>
    rw [response,h₀,h₁]
    push_cast
    ring

theorem above {z : ℝ} (hz : 4 ≤ z) (n : ℕ) : n ≤ response z n ∧
    response z n + 1 ≤ response z (n+1) := by
  induction n with
  | zero => norm_num [response]
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨le_trans (add_le_add_left ih.1 _) ih.2,?_⟩
    rw [response]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ response z (n+1) by
      linarith [Nat.cast_nonneg (α := ℝ) n])]

/-- Every length of transient growth can be forced strictly below the
critical parameter. No lower bound on 4-z is imposed. -/
theorem neighborhood (n : ℕ) (hn : 0 < n) :
    ∃ c : ℝ, 3 < c ∧ c < 4 ∧ ∀ z ≥ c, (n:ℝ)/2 ≤ response z n := by
  have hp : (n:ℝ)/2 < response 4 n := by
    rw [critical]
    exact half_lt_self (by positivity)
  have he := (response_continuous n).continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨max (7/2) (4-ε/2),?_,?_,?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  · exact max_lt (by norm_num) (by linarith)
  intro z hz
  rcases le_total 4 z with h|h
  · exact (half_le_self (Nat.cast_nonneg _)).trans (above h n).1
  · refine (hδ (y := z) ?_).le
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(le_max_right _ _).trans hz]

end EdgeCFL
end SeedCore.V5.B8Energy
