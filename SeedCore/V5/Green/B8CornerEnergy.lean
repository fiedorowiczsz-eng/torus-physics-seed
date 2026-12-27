import SeedCore.V5.Green.B8CornerData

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

namespace Choice
variable {t : ℕ → ℝ} (b : Choice t)

def source : K → ℝ := Function.extend b.key (fun j => (2*size j)^2) 0

theorem component_power (k : K) : 0 ≤ b.source k := by
  by_cases hk : k ∈ Set.range b.key
  · obtain ⟨j,rfl⟩ := hk
    rw [source,b.injective.extend_apply]
    positivity
  rw [source,Function.extend_apply' _ _ _ hk]
  exact le_rfl

theorem estimate (j : ℕ) {k : K} (hk : k = b.key j ∨ k = -b.key j) :
    raw b.datum k ^ 2 ≤ b.source k + b.source (-k) := by
  have hh := (sq_le_sq₀ (show 0 ≤ raw b.datum k from norm_nonneg _)
    (mul_nonneg (by norm_num) (size_pos j).le)).mpr (b.raw_bound j k hk)
  have he : b.source (b.key j) = (2*size j)^2 := by rw [source,b.injective.extend_apply]
  apply hh.trans
  rw [← he]
  rcases hk with rfl|rfl
  · exact le_add_of_nonneg_right (b.component_power _)
  · rw [neg_neg]
    exact le_add_of_nonneg_left (b.component_power _)

/-- A single real finite-energy transverse input shared by the entire
family of meshes. It does not depend on the clock at the evaluation time. -/
theorem finite : FiniteEnergy b.datum := by
  have hi : Summable b.source := by
    refine (summable_extend_zero b.injective).mpr ?_
    simpa only [mul_pow] using size_sum.mul_left (2^2:ℝ)
  have hj : Summable (fun k => b.source (-k)) :=
    hi.comp_injective (Equiv.neg K).injective
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hi.add hj)
  intro k
  rcases b.cases_on k with hz | ⟨j,hj',_⟩
  · have hh : raw b.datum k = 0 := by
      simp [raw,hz,observe,transport_apply]
    rw [hh]
    simpa using add_nonneg (b.component_power k) (b.component_power (-k))
  exact b.estimate j hj'

end Choice

end EdgeCFL
end SeedCore.V5.B8Energy
