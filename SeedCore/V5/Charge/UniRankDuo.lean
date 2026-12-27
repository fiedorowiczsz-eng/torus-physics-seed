import SeedCore.V5.Charge.UniRankFailure
import SeedCore.V5.Charge.ChargeCPartners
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Recovery

open SeedCore.V5.Product SeedCore.V5.ChargeC
open SeedCore.L5_DiracMaxwellTwoSpecies
open Real (pi)
open Filter hiding pi join
open Topology

variable {n : Fin 3 → ℕ} [∀ j, NeZero (n j)]

/-- Preserve both densities while forgetting the directions of the spinors.
This makes the dynamical obstruction nonvacuous for exactly two flavours. -/
def twoDensities (n : Fin 3 → ℕ) : SiteEncoding n (Fin 2) :=
  fun _ X i => balancedWeyl (Real.sqrt (diracDensity (X i))) 0

theorem two_density (p : DiracSpinor) :
    jrDensity (balancedWeyl (Real.sqrt (diracDensity p)) 0) = 2*diracDensity p := by
  rw [balanced_number,Real.sq_sqrt]
  unfold diracDensity normSq
  positivity

theorem duo_prepared (c : Couplings) (b : Mode) (q : ℝ) (Φ : Scalar n) :
    Prepared (duo c b q) q Φ (twoDensities n) := by
  intro P D E hg
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    simp [gaussSU,dataWorld,covDivE,bracket,onData,twoDensities,balanced_charge]
  · intro x
    have hh := congrFun hg x
    simp only [twoSpeciesGauss,Pi.zero_apply] at hh
    simp [gaussR,dataWorld,onData,twoDensities,duo,Fin.sum_univ_two,pol,two_density]
    linarith
  · simp [particles,dataWorld,duo,Fin.sum_univ_two,onData,twoDensities,number,two_density,
      pairNumber,← Finset.mul_sum]

theorem duo_failure (L : FacesAt n) (c : Couplings) (b : Mode) {q : ℝ}
    (hq : q ≠ 0) (Φ : Scalar n) :
    Prepared (duo c b q) q Φ (twoDensities n) ∧
    ∃ B : Finset ℝ, 0 ∈ B ∧ B.card ≤ 7 ∧ ∀ F, Prepared (duo c b q) q Φ F →
      ∃ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 ∧
      ∃ a x, ∃ v ∈ B, Mismatch L (duo c b q) q Φ F P D E a x v := by
  obtain ⟨B,h₀,hB,h⟩ := magnetic_failure L (duo c b q) hq (by simp)
  exact ⟨duo_prepared c b q Φ, B,h₀,by simpa using hB,h Φ⟩

end SeedCore.V5.Recovery
