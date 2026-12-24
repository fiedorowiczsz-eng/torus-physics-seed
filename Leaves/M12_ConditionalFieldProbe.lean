import SeedCore.Spine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Leaves.M12_ConditionalFieldProbe — Sonda fizyczna M12 z jawną bramką `CoexistingSitesGate`

Demonstruje uczciwą pracę na gałęziach fizycznych:
- Korzysta z kanonicznych typów `L2_Memory240.Box240`, `L2_Memory240.locate240` oraz `L0_Seed.normSq`.
- Przyjmuje jawnie `(G : SeedCore.Gates.CoexistingSitesGate)` jako gniazdo hipotez.
- `KernelInspector` odnotowuje zarówno linię przyczynową do `L0_Seed`, jak i aktywną bramkę `CoexistingSitesGate`.
-/

set_option autoImplicit false

namespace Leaves.M12_ConditionalFieldProbe

open SeedCore

/-- Całkowita suma kwadratów norm na wszystkich 240 węzłach przestrzeni `Box240`. -/
noncomputable def totalFieldNormSq (G : Gates.CoexistingSitesGate) (ψ : G.fieldConfig) : ℝ :=
  ∑ x : L2_Memory240.Box240, L0_Seed.normSq (G.readSite ψ x)

/-- Ewolucja pola pod warunkiem `CoexistingSitesGate` zachowuje całkowitą normę w 240 węzłach. -/
theorem m12_total_field_norm_conserved (G : Gates.CoexistingSitesGate)
    (ω : ℝ) (ψ : G.fieldConfig) :
    totalFieldNormSq G (G.evolveField ω ψ) = totalFieldNormSq G ψ := by
  unfold totalFieldNormSq
  refine Finset.sum_congr rfl ?_
  intro x _
  exact G.site_step_preserves_norm ω ψ x

/-- Istnieją dwa różne miejsca zegarowo-bitowe `locate240 x ≠ locate240 y` z niezależnym wzbudzeniem lokalnym. -/
theorem m12_localized_site_contrast_exists (G : Gates.CoexistingSitesGate) :
    ∃ (x y : L2_Memory240.Box240) (ψ : G.fieldConfig),
      L2_Memory240.locate240 x ≠ L2_Memory240.locate240 y ∧
      L0_Seed.normSq (G.readSite ψ x) = 1 ∧
      L0_Seed.normSq (G.readSite ψ y) = 0 := by
  let x₀ : L2_Memory240.Box240 := (0, 0, 0)
  let y₀ : L2_Memory240.Box240 := (1, 0, 0)
  have hxy : x₀ ≠ y₀ := by decide
  have hloc : L2_Memory240.locate240 x₀ ≠ L2_Memory240.locate240 y₀ :=
    L2_Memory240.locate240_injective.ne hxy
  obtain ⟨ψ, h1, h0⟩ := G.independent_local_excitation x₀ y₀ hxy
  exact ⟨x₀, y₀, ψ, hloc, h1, h0⟩

end Leaves.M12_ConditionalFieldProbe
