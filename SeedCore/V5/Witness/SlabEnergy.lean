import SeedCore.V5.Witness.SlabLift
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

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

theorem equal_inner (v w : SeedPair) :
    diracInner (minus v) (minus w) = diracInner (plus v) (plus w) := by
  simp [minus,plus,diracInner,pairInner,add_comm]

theorem inner_both (v w : SeedPair) :
    jrInner (both v) (both w) = 2 * diracInner (plus v) (plus w) := by
  simp [both_eval,jrInner,Fin.sum_univ_two,equal_inner,two_mul]

theorem energy_of_colours (b : Mode) (m r q : ℝ) (a : Plane) (v : Amp)
    (Φ : Scalar twoSites) :
    (∑ x, (jrInner (colours v x)
      (op b m r 0 (parallelLink q (fun _ _ => 1) (sheet a)) Φ (colours v) x)).re) =
    2 * matterEnergy m r q (sheet a) (up v) := by
  rw [held_spin,matterEnergy,H_up,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [colours,inner_both,up]

theorem massive_energy (c : Couplings) (b : Mode) (q : ℝ) (w : Variables)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    energy (duo c b q) (atRest w) =
      twoSpeciesTotalEnergy c.m c.r q (up (flip w.1)) (up w.1) (sheet w.2.1) (sheet w.2.2) := by
  have hb : bosonic c (bare (atRest w).1) = 0 := colour_vacuum_energy c hv
  have hm : kinetic (atRest w).2.1 = 0 := by
    change kinetic (0 : Mom twoSites) = 0
    simp [kinetic]
  rw [energy,vEnergy,hm,show (duo c b q).c = c from rfl,hb,Fin.sum_univ_two]
  simp [matterTerm,spinH,Model.y,hy,linksAt,atRest,members,duo,pol,energy_of_colours,
    twoSpeciesTotalEnergy]
  ring

theorem massive_particles (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) :
    particles (duo c b q) (atRest w) = 2 * ∑ x, diracDensity (up w.1 x) := by
  simp [particles,Fin.sum_univ_two,duo,atRest,members,number,colours,up,flip,
    (scalar_density _).1,(scalar_density _).2,← Finset.mul_sum]
  ring

theorem massive_norms {m r q : ℝ} {w : ℝ → Variables} (hw : Dynamics m r q w)
    (t : ℝ) :
    (∑ x, diracDensity (up (w t).1 x)) = ∑ x, diracDensity (up (w 0).1 x) ∧
    (∑ x, diracDensity (up (flip (w t).1) x)) = ∑ x, diracDensity (up (w 0).1 x) := by
  have h := (jrBranch_norms pole_unit (P := fun u => up (w u).1)
    (D := fun u => up (flip (w u).1)) (old_equation hw pole_unit).1 t 0).1
  refine ⟨h,?_⟩
  rw [← h]
  exact Finset.sum_congr rfl fun x _ => (scalar_density ((w t).1 x)).2

end SeedCore.V5.Slab
