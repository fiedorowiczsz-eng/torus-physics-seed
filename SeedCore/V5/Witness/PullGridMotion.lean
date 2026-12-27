import SeedCore.V5.Witness.PullGridFields
import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.Unification.UniTrajectories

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
variable {ι : Type} (p : Cover n l)

variable [Fintype ι]

/-- Pullback preserves and reflects the seven pointwise equations. In
particular, no factor of the covering degree enters an equation of motion. -/
theorem local_iff (d : Model ι) (z : ℝ → World l ι) :
    LocalSystem d (p.world ∘ z) ↔ LocalSystem d z := by
  simp only [LocalSystem, Function.comp_apply, world, p.spinH_site,
    p.colourRHS_site, p.phiRHS_site, p.currentR_site]
  simp only [config, mom, p.magnetic_site]
  simp only [edge, node, p.onto.forall]

theorem motion_iff (d : Model ι) (z : ℝ → World l ι) :
    Motion d (p.world ∘ z) ↔ Motion d z := by
  rw [← local_equations, ← local_equations, p.local_iff]

theorem hamilton_iff (d : Model ι) (z : ℝ → World l ι) :
    HamiltonPath d (p.world ∘ z) ↔ HamiltonPath d z := by
  rw [identity_single_field, identity_single_field, p.local_iff]
  simp only [Function.comp_apply, p.valid_iff]

/-- Calibration is used only after the pointwise comparison. It identifies
the derivative-defined SU(2) and Higgs forces on all configurations. -/
theorem forceU_mom (d : Model ι) (w : Config l ι) :
    forceU d (p.config w) = p.mom (forceU d w) := by
  refine Prod.ext ?_ ?_
  · funext a x
    apply color_ext
    intro K
    rw [(calibrated_model d).1, p.colourRHS_site]
    exact ((calibrated_model d).1 w a (p.site x) K).symm
  · funext x
    apply color_ext
    intro K
    rw [(calibrated_model d).2, p.phiRHS_site]
    exact ((calibrated_model d).2 w (p.site x) K).symm

theorem speed_world (d : Model ι) (s : World l ι) :
    speed d (p.world s) = p.world (speed d s) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext (p.forceU_mom d s.1) ?_)
  · funext i x
    exact congrArg (fun X : IsoSpinor => (-Complex.I) • X) (p.spinH_site d s.1 i x)
  · funext a x
    exact congrArg₂ (fun u v : ℝ => u - v) (p.magnetic_site s.1.2.1 a x)
      (p.currentR_site d s.1 a x)

/-- A unique solution on the large lattice among *all* competitors, with
no periodicity, physicality or sector assumption on a competing curve. -/
theorem certified {d : Model ι} {s : World l ι} {t₀ : ℝ} {z : ℝ → World l ι}
    (h : Certified d s t₀ z) : Certified d (p.world s) t₀ (p.world ∘ z) :=
  certify (congrArg p.world h.start) ((p.motion_iff d z).mpr h.evolves)
    (fun t => (p.valid_iff (z t)).mpr (h.valid_all t))

theorem from_initial {d : Model ι} {t₀ : ℝ} {z : ℝ → World l ι} {w : ℝ → World n ι}
    (hz : LocalSystem d z) (hw : LocalSystem d w) (h₀ : w t₀ = p.world (z t₀)) :
    w = p.world ∘ z :=
  hw.equality ((p.local_iff d z).mpr hz) (t₀ := t₀) h₀

end Cover

end SeedCore.V5.PullGrid
