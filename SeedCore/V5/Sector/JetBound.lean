import SeedCore.V5.Sector.JetCriterion
import SeedCore.V5.Sector.JetFinite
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

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.JetFinite SeedCore.V5.LockU
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- A finite system depending on the initial state alone. The field
and the iterates are fixed by the couplings and the lattice. -/
def Passes (c : Couplings) (b : Mode) (q : ℝ) (N : ℕ) (s : RadialState n) :=
  ∀ x : Sites n, ∀ k ≤ N, ((along (system c b q))^[k] (momentum x)) s = 0

/-- Uniform in *all* initial data, all target radii and all initial
times. Existence of an order, without an effective upper bound. -/
theorem finite_radial_test (c : Couplings) (b : Mode) (q : ℝ) :
    ∃ N : ℕ, ∀ (s : RadialState n) (u : ℝ) (z : ℝ → RadialState n),
      Solves c b q z → z u = s →
      ((∀ t, (z t).2.2.1 = s.2.2.1) ↔ Passes c b q N s) := by
  obtain ⟨N,hN⟩ := finite_test (system c b q) (generated (n := n) q) (generated_fg q)
    (closed c b q) momentum (generated_pi q)
  refine ⟨N,?_⟩
  rintro s u z hz rfl
  exact (position_constant hz u).trans (hN z hz u)

theorem finite_higgs_test (c : Couplings) (b : Mode) (q : ℝ) :
    ∃ N : ℕ, ∀ (s : RadialState n) (u : ℝ) (z : ℝ → World n Four),
      Motion (quartet c b q) z → z u = toWorld s →
      ((∀ t, (z t).1.1.2 = radialField s.2.2.1 ∧ (z t).2.1.2 = 0) ↔ Passes c b q N s) := by
  obtain ⟨N,hN⟩ := finite_test (system c b q) (generated (n := n) q) (generated_fg q)
    (closed c b q) momentum (generated_pi q)
  refine ⟨N,?_⟩
  intro s u z hz hi
  obtain ⟨hr,hs⟩ := locked_solution hz hi
  rw [world_constant hz hi]
  have h := hN _ hr u
  rw [hs] at h
  exact h

end SeedCore.V5.Polynomial
