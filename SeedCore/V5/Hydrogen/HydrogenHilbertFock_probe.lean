import SeedCore.V5.Fock.B6AlmostEverywhere
import SeedCore.V5.Hydrogen.B6HilbertBridge
import SeedCore.V5.Fock.B6IntegralSpectrum
import SeedCore.V5.Hydrogen.B6SpinCenter

/-!
# Pauli levels, SO(4) and the Fock equation

B6Hilbert and B6Action give a compact Hamiltonian and a strongly continuous
unitary action on the completion. B6Sphere.transform diagonalizes the actual
chordal integral and intertwines rotations. The Coulomb equation is specified
independently of SEED microdynamics. Its coupling must have the right sign.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Module
open scoped Real
namespace SeedCore.V5.HydrogenHilbertFock
open B6Sphere B6Hilbert B6Fock SeedCore.L5_HydrogenLevels

/-- Same multiplicity in three realizations. A solution given only almost
everywhere still selects one block, and rotations act in that block. -/
theorem multiplicity_and_action {a g : ℝ} (ha : 0 < a) {ψ : P → ℂ}
    (hn : ¬ ψ =ᵐ[volume] (0 : P → ℂ)) (h : CoulombAE a g ψ) :
    0 < g ∧ ∃! k : ℕ, a = scale g k ∧
      finrank ℂ (End.eigenspace
        (pauliH_hilbert ((g*π^2)^2) : End ℂ Hilbert) ((-a^2 : ℝ) : ℂ)) = (k+1)^2 ∧
      finrank ℂ (End.eigenspace (integralOperator : End ℂ H) (value k : ℂ)) = (k+1)^2 ∧
      finrank ℂ (LinearMap.range (momentumLinear ha k)) = (k+1)^2 ∧
      ∃! x : Block k, ψ =ᵐ[volume] momentum ha x ∧
        ∀ R : B6Cover.SO4, inMomentum ha R ψ (g • ∫ q, ψ q) =ᵐ[volume]
          momentum ha (rotateBlock R x) := by
  obtain ⟨hg,k,⟨hs,x,hx,hu⟩,hk⟩ := (ae_classification ha hn).mp h
  have he := pauliH_hilbert_multiplicity (e := (g*π^2)^2) (by positivity) k
  rw [scale_energy,← hs] at he
  refine ⟨hg,k,⟨hs,he,integral_multiplicity k,(momentum_block ha hs).2,
    x,⟨hx,ae_rotation ha hs x hx⟩,fun y hy => hu y hy.1⟩,?_⟩
  exact fun j hj => hk j ⟨hj.1,(momentum_ae ha hj.1).mp h⟩

end SeedCore.V5.HydrogenHilbertFock
