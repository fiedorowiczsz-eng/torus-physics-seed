import SeedCore.V5.Green.B8StencilWeak
import SeedCore.V5.Green.B8SourcePairing
import SeedCore.V5.Green.B8CellInversion

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian
variable {N : ℕ → ℕ} {h : ℕ → ℝ} {f : X → ℝ}

theorem charge_at_zero (H : Refinement N h) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun j => ∫ x, cell (N j) (h j) x * diffOp (h j) f x) atTop (𝓝 (f 0)) := by
  have ht := source_pairing (f := fun x => f (0-x)) H (hf.comp (continuous_const.sub continuous_id') :
    Continuous (fun x => f (0-x))) (shift_compact hs 0)
  simpa only [reflected,sub_zero] using ht

/-- Derivation of the delta normalization from the actual neutralized SEED
Green solve. No continuum fundamental solution is used in this argument. -/
theorem fundamental_from_lattice : Fundamental := by
  intro g hg hs
  exact tendsto_nhds_unique (weak_stencil Example.refines hg hs)
    (charge_at_zero Example.refines hg.continuous hs)

/-- Strong and weak tests use the same sign of the physical operator. -/
theorem grid_recovers (H : Refinement N h) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : Site, ‖position (h j) z‖ ≤ R →
      |solve (N j) (h j) (fun x => -Δ f x) z - f (position (h j) z)| < ε :=
  recover_grid fundamental_from_lattice H hf hs R hε

theorem fundamental_at (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (x : X) :
    (∫ y, (1 / (4 * π * ‖y‖)) * (-Δ f (x-y))) = f x :=
  congrFun (fundamental_inverse fundamental_from_lattice hf hs) x

end SeedCore.V5.B8PhysicalGreen
