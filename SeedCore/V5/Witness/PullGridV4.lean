import SeedCore.V5.Witness.PullGridFields
import SeedCore.L5_DiracMaxwellTwoSpecies

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

namespace Cover

variable {n l : Fin 3 → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (l a)]
variable (p : Cover n l)

theorem diracWilsonH_site (m r q : ℝ) (A : LinkArray l) (X : DiracField l) (x : Sites n) :
    diracWilsonH m r q (p.edge A) (p.node X) x = diracWilsonH m r q A X (p.site x) := by
  simp only [diracWilsonH, weylKin, covDiff, massWilsonOp, wilsonLap, gridLink, edge, node,
    p.forward, p.backward]

theorem diracWilsonCurrent_site (r q : ℝ) (A : LinkArray l) (X : DiracField l)
    (a : Fin 3) (x : Sites n) :
    diracWilsonCurrent r q (p.edge A) (p.node X) a x =
      diracWilsonCurrent r q A X a (p.site x) := by
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    gridLink, edge, node, p.forward]

theorem twoCurrent_site (r q : ℝ) (A : LinkArray l) (D P : DiracField l)
    (a : Fin 3) (x : Sites n) :
    twoSpeciesCurrent r q (p.edge A) (p.node D) (p.node P) a x =
      twoSpeciesCurrent r q A D P a (p.site x) := by
  simp only [twoSpeciesCurrent, p.diracWilsonCurrent_site]

theorem twoGauss_site (q : ℝ) (D P : DiracField l) (E : LinkArray l) (x : Sites n) :
    twoSpeciesGauss q (p.node D) (p.node P) (p.edge E) x =
      twoSpeciesGauss q D P E (p.site x) := by
  simp only [twoSpeciesGauss, p.divergence_site, node]

/-- v4 orders its two fields as (+q, −q), hence D precedes P. The real
Maxwell field is pulled back without a scale factor or a background. -/
theorem twoSpecies_iff (m r q : ℝ) (D P : ℝ → DiracField l) (A E : ℝ → LinkArray l) :
    DiracMaxwellTwoSpecies m r q (p.node ∘ D) (p.node ∘ P) (p.edge ∘ A) (p.edge ∘ E) ↔
      DiracMaxwellTwoSpecies m r q D P A E := by
  simp only [DiracMaxwellTwoSpecies, Function.comp_apply, p.diracWilsonH_site,
    p.magnetic_site, p.twoCurrent_site]
  simp only [edge, node, p.onto.forall]

end Cover

end SeedCore.V5.PullGrid
