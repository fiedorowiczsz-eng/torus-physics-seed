import SeedCore.V5.Witness.UniPairSupport
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Matched

open SeedCore.V5.Product SeedCore.V5.LockU SeedCore.V5.RadialU SeedCore.V5.PairN
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5
open SeedCore.V5.B1Restrict (currentAligned densityAligned scalarBalanced halfBranch capEnergy)
open SeedCore.V5.B1Bridge (axisPath axisState G)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q lam v : ℝ}

open Filter hiding join
open Topology

/-- At the same initial data, two genuinely different Hamiltonians
produce the same electromagnetic and fermionic history on the small
branch. Both uniqueness statements concern unrestricted competitors. -/
theorem small_comparison (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (hl : 0 ≤ lam) (hv : lam = 0 ∨ v ^ 2 = 1) (hs : 48 * q ^ 2 ≤ Real.pi ^ 2) :
    ∃ (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      PairN.Solution u q 0 P D A E ∧ Excitation u q P D A E ∧ LocalNeutral u q P D A E ∧
      (∀ b, Realization u (params lam v hl) b q 0 P D A E) ∧
      Tendsto (fun t => flux (A t) 2 0 0 / t ^ 2) (𝓝[≠] 0) (𝓝 (-q)) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), q * flux (A t) 2 0 0 < 0) ∧
      (∀ t, halfBranch q (A t)) ∧ (∀ t x, G q (axisPath u q (paired u P D) A E t) x = 0) ∧
      ∀ z : ℝ → Phase n, (z 0 = axisState u q (join u layerP layerD) 0 0 ∧
        B1General.motion (params lam v hl) (capEnergy q) q z) ↔
        z = axisPath u q (paired u P D) A E := by
  obtain ⟨P,D,A,E,h,hx,he⟩ := uniform_cap hu hq hn hl hv hs
  exact ⟨P,D,A,E,h,hx,h.local_zero hu,fun b => of_solution hu hl hv b h,
    hx.quadratic h.initE,hx.signed h.initE hq,he⟩

theorem large_comparison (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    (hl : 0 ≤ lam) (hv : lam = 0 ∨ v ^ 2 = 1) (M : ℝ) :
    ∃ (k : ℕ) (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n),
      LargeWitness u q M k P D A E ∧
      (∀ b, Realization u (params lam v hl) b q (wound q k) P D A E) ∧
      Outside q (A 0) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), Huge q M (A t) ∧ Outside q (A t) := by
  obtain ⟨k,P,D,A,E,h⟩ := large_witness hu hq hn M
  have he {t : ℝ} (hh : Huge q M (A t)) : Outside q (A t) :=
    above_full_turn (A := A t) (i := 2) (j := 0) (x := 0)
      ((le_max_right M (2*Real.pi)).trans_lt hh.1)
  exact ⟨k,P,D,A,E,h,fun b => of_solution hu hl hv b h.core,
    he h.huge,h.dynamic.mono (fun _ hv => ⟨hv.1,he hv.1⟩)⟩

end SeedCore.V5.Matched
