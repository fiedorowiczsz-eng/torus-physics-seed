import SeedCore.V5.Green.B8DeltaErrorDistinct
import Mathlib.Topology.Order.LiminfLimsup

/-!
The constants for odd and even widths are precisely the lower and
upper limits of the normalized distance for the complete sequence.
The period can vary independently of the resolution.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem eventually_of_both_parities {P : ℕ → Prop}
    (h₀ : ∀ᶠ n in atTop, P (parityIndex 0 n)) (h₁ : ∀ᶠ n in atTop, P (parityIndex 1 n)) :
    ∀ᶠ k in atTop, P k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₀.and h₁)
  filter_upwards [eventually_ge_atTop (2 * N)] with k hk
  have he := hN (k / 2) (by omega)
  rcases (show k = parityIndex 0 (k / 2) ∨ k = parityIndex 1 (k / 2) by
    change k = 2 * (k / 2) + 0 ∨ k = 2 * (k / 2) + 1
    omega) with h | h
  · exact (congrArg P h).mpr he.1
  · exact (congrArg P h).mpr he.2

theorem parity_extrema {f : ℕ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h₀ : Tendsto (f ∘ parityIndex 0) atTop (𝓝 a))
    (h₁ : Tendsto (f ∘ parityIndex 1) atTop (𝓝 b)) :
    liminf f atTop = a ∧ limsup f atTop = b := by
  have hlo (c : ℝ) (hc : c < a) : ∀ᶠ k in atTop, c ≤ f k :=
    eventually_of_both_parities (h₀.eventually (le_mem_nhds hc))
      (h₁.eventually (le_mem_nhds (hc.trans_le hab)))
  have hhi (c : ℝ) (hc : b < c) : ∀ᶠ k in atTop, f k ≤ c :=
    eventually_of_both_parities (h₀.eventually (ge_mem_nhds (hab.trans_lt hc)))
      (h₁.eventually (ge_mem_nhds hc))
  have hl : IsBoundedUnder (· ≥ ·) atTop f := ⟨a - 1, hlo _ (by linarith)⟩
  have hu : IsBoundedUnder (· ≤ ·) atTop f := ⟨b + 1, hhi _ (by linarith)⟩
  constructor
  · apply le_antisymm
    · exact liminf_le_of_le hl fun _ h ↦ ge_of_tendsto h₀ ((parityIndex_tendsto 0).eventually h)
    · exact le_of_forall_lt_imp_le_of_dense fun c hc ↦
        le_liminf_of_le hu.isCobounded_flip (hlo c hc)
  · apply le_antisymm
    · exact le_of_forall_gt_imp_ge_of_dense fun c hc ↦
        limsup_le_of_le hl.isCobounded_flip (hhi c hc)
    · exact le_limsup_of_le hu fun _ h ↦ le_of_tendsto h₁ ((parityIndex_tendsto 1).eventually h)

theorem torusKernelError_extrema {L : ℕ → ℝ} (hL : ∀ᶠ k in atTop, 0 < L k) :
    let ratio := fun k ↦ torusKernelError (L k) k / √(periodMesh (L k) k)
    liminf ratio atTop = errorCoefficient 0 ∧ limsup ratio atTop = errorCoefficient 1 := by
  intro ratio
  have he (d : Fin 2) : Tendsto (ratio ∘ parityIndex d) atTop (𝓝 (errorCoefficient d)) :=
    torusKernelError_parity_limit (L := L ∘ parityIndex d) d tendsto_id
      ((parityIndex_tendsto d).eventually hL)
  exact parity_extrema errorCoefficient_strict.le (he 0) (he 1)

end SeedCore.V5.B8Delta
