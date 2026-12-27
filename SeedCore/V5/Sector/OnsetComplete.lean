import SeedCore.V5.Sector.OnsetDelay
import SeedCore.V5.Sector.UniLocked
import SeedCore.V5.Unification.UniFrozen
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

namespace SeedCore.V5.Onset

open SeedCore.V5.Product
open Filter Topology

open SeedCore.V5.Slab SeedCore.V5.LightU SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.LockU (Fixed)

theorem initial_law (c : Couplings) (b : Mode) (q : ℝ) :
    Law (quartet c b q) (toWorld launch) := by
  apply (law_lock_iff c b q _ _ _ _ _ _).mpr
  funext x
  simp only [launch,twoSpeciesGauss,divergence,diff,Pi.zero_apply,up,Slab.flip,(scalar_density _).2,
    sub_self,mul_zero,Finset.sum_const_zero]

theorem launch_particles (c : Couplings) (b : Mode) (q : ℝ) :
    particles (quartet c b q) (toWorld launch) = 2 := by
  have he : ∑ x, diracDensity (up (Slab.flip seedMatter) x) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ => (scalar_density (seedMatter x)).2) initial_pop
  rw [toWorld,launch,lock_particles]
  simp only [he,initial_pop]
  norm_num

def faceB (z : ℝ → RState) (t : ℝ) :=
  SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (z t).2.1.1 2 0 0

/-- Neutral matter with a delayed Higgs response, without any injected
electric field, magnetic seed, or initial radial imbalance. -/
theorem late_higgs (c : Couplings) (b : Mode) (q : ℝ)
    (hm : c.m = 0) (hr : c.r = 0) (hv : vacuum c) (hy : c.gY ≠ 0) (hq : q ≠ 0) :
    ∃! z : ℝ → RState, z 0 = launch ∧ Solves c b q z ∧
      Certified (quartet c b q) (toWorld launch) 0 (toWorld ∘ z) ∧
      (∀ t, Fixed (toWorld (z t)) ∧ Law (quartet c b q) (toWorld (z t)) ∧
        particles (quartet c b q) (toWorld (z t)) = 2) ∧
      (∀ x, driveY c b z x 0 = 0) ∧
      Jet (faceB z) 2 (-q) ∧ Jet (driveY c b z 0) 4 (-2*c.gY^2*q^2) ∧
      Jet (excess z 0) 6 (c.gY^2*q^2/15) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), driveY c b z 0 t < 0 ∧ 1 < (z t).2.2.1 0 ∧ faceB z t ≠ 0) := by
  obtain ⟨z,⟨hi,hz⟩,hu⟩ := radial_global c b q launch 0
  have hc := radial_certificate hz hi
  obtain ⟨h₀,h₁⟩ := delayed_strict hm hr hv hy hq hz hi
  have hs := driveY_jet hm hr hz hi 0
  have hf := delayed hm hr hv hz hi 0
  rw [show occupied 0 = 1 by simp [occupied],mul_one] at hs hf
  exact ⟨z,⟨hi,hz,hc,fun t => ⟨lock_in_fix _,hc.zero_constraints (initial_law c b q) t,
    (hc.total_all t).trans (launch_particles _ _ _)⟩,h₀,flux_jet hz hi,hs,hf,h₁⟩,
    fun y h => hu _ ⟨h.1,h.2.1⟩⟩

end SeedCore.V5.Onset
