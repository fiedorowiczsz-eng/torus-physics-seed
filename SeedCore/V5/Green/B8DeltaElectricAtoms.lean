import SeedCore.V5.Green.B8DeltaElectricSampleLimit
import SeedCore.V5.Green.B8DeltaElectricDistribution

/-!
Atomic measures carried by the midpoints of the actual SEED links.
Their divergence converges to the Dirac mass in test order one. Their
difference from the negative gradient of the atomic potential vanishes
in the distribution topology.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory TopologicalSpace Filter Real
open scoped Distributions Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {n : ℕ∞} {Ω : Opens R3}

def linkDistribution (Ω : Opens R3) (n : ℕ∞) (k : ℕ) (h : ℝ) (a : Fin 3) : 𝓓'^{n}(Ω, ℝ) :=
  ∑ i : Cube k, (h ^ 3 * electricLink h (center k) i a) •
    Distribution.delta (edgeMid h (center k) i a)

theorem linkDistribution_apply (k : ℕ) (h : ℝ) (a : Fin 3) (φ : 𝓓^{n}(Ω, ℝ)) :
    linkDistribution Ω n k h a φ = sampledLink k h a φ := by
  let ev : 𝓓'^{n}(Ω, ℝ) →+ ℝ :=
    { toFun := fun T ↦ T φ
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change ev (linkDistribution Ω n k h a) = _
  rw [linkDistribution, map_sum]
  rfl

theorem tendsto_linkDistribution (Ω : Opens R3) (n : ℕ∞) (a : Fin 3)
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ linkDistribution Ω n (k j) (h j) a) l
      (𝓝 (electricDistribution Ω n a)) := by
  have hp : ∀ᶠ j in l, 0 < h j ∧ h j ≤ 1 :=
    (hh.eventually self_mem_nhdsWithin).and
      ((hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos))
  refine tendsto_distribution_of_bound hp ?_ ?_
  · intro R hr
    have hu := electricBound_pos
    refine ⟨8 * π * electricBound * (R + 3), by positivity, ?_⟩
    intro j hj φ hs B hB hφ
    rw [linkDistribution_apply]
    exact sampledLink_bound (k j) hj.1 hj.2 a hr hs hB hφ
  · intro φ
    simp only [linkDistribution_apply, electricDistribution_apply]
    exact sampledLink_limit hh hL a φ.continuous φ.hasCompactSupport

theorem tendsto_divergence_linkDistribution (Ω : Opens R3)
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ ∑ a, Distribution.lineDerivCLM (k := 0) (n := 1) (axes a)
      (linkDistribution Ω 0 (k j) (h j) a)) l (𝓝 (Distribution.delta (0 : R3))) := by
  rw [← electricDistribution_C1 Ω]
  apply tendsto_finsetSum
  intro a _
  exact ((Distribution.lineDerivCLM (Ω := Ω) (F := ℝ) (k := 0) (n := 1) (axes a)).continuous.tendsto
    _).comp (tendsto_linkDistribution Ω 0 a hh hL)

theorem tendsto_link_plus_gradient (Ω : Opens R3) (a : Fin 3)
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ linkDistribution Ω 1 (k j) (h j) a +
      Distribution.lineDerivCLM (k := 0) (n := 1) (axes a) (gridDistribution Ω 0 (k j) (h j)))
      l (𝓝 0) := by
  have he := (tendsto_linkDistribution Ω 1 a hh hL).sub
    (tendsto_negative_gradient_gridDistribution Ω a (r := 0) (n := 1) (by norm_num) hh hL)
  simpa only [sub_neg_eq_add, sub_self] using he

end SeedCore.V5.B8Delta
