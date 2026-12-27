import SeedCore.V5.Witness.SlabBoundKinetic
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

open SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (halfBranch capEnergy capMagnetic)
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {v q : ℝ}
  {c : Couplings} {b : Mode} {z : ℝ → Duo n}

theorem kinetic_lift (p : Cover n twoSites) (q : ℝ) (a : Plane) (v : Amp) :
    -(∑ x, diracDensity (p.node (up v) x)) ≤
      matterEnergy 0 0 q (p.edge (sheet a)) (p.node (up v)) := by
  rw [p.matterEnergy_pull]
  change -(∑ x, (fun y => diracDensity (up v y)) (p.site x)) ≤ _
  rw [p.sum (fun y => diracDensity (up v y)),← mul_neg]
  exact mul_le_mul_of_nonneg_left (kinetic_cost q a v) (Nat.cast_nonneg _)

theorem bound_kinetic (p : Cover n twoSites) (q : ℝ) (w : Variables) :
    let s := p.slab w
    emEnergy s.1.2.1 s.2.2 ≤ twoSpeciesTotalEnergy 0 0 q (readD s) (readP s) s.1.2.1 s.2.2 +
      ((∑ x, diracDensity (readD s x)) + ∑ x, diracDensity (readP s x)) := by
  dsimp only
  rw [twoSpeciesTotalEnergy,p.readP_slab,p.readD_slab]
  have hD : -(∑ x, diracDensity (p.node (up (flip w.1)) x)) ≤ matterEnergy 0 0 q
      (p.slab w).1.2.1 (p.node (up (flip w.1))) := kinetic_lift p q w.2.1 (flip w.1)
  have hP : -(∑ x, diracDensity (p.node (up w.1) x)) ≤ matterEnergy 0 0 (-q)
      (p.slab w).1.2.1 (p.node (up w.1)) := kinetic_lift p (-q) w.2.1 w.1
  linarith only [hD,hP]

theorem slab_shape (hw : Launch h c b q v z) (hy : c.gY = 0)
    (hv : RadialU.vacuum c) (t : ℝ) : ∃ w, z t = (parity h).slab w := by
  have he := (launch h c b q v hy hv).pair.certified
  rw [he.unique z hw.pair.certified.start hw.pair.certified.evolves]
  exact ⟨_,rfl⟩

theorem cost_bound (hm : c.m = 0) (hr : c.r = 0) (hy : c.gY = 0)
    (hv : RadialU.vacuum c) (hw : Launch h c b q v z) (t : ℝ) :
    signal (z t)^2 ≤ v^2/2 + 2 := by
  obtain ⟨w,he⟩ := slab_shape hw hy hv t
  have hk := bound_kinetic (parity h) q w
  dsimp only at hk
  have hh := hw.pair.energy_v4 t
  rw [hm,hr] at hh
  rw [← he,← hh,(hw.pair.populations t).1,
    (hw.pair.populations t).2] at hk
  have ht : energy (duo c b q) (z t) = energy (duo c b q) (z 0) :=
    energy_constant _ hw.pair.certified.evolves t 0
  rw [ht,hw.initial_energy] at hk
  have hpos : (0 : ℝ) < (parity h).degree := Nat.cast_pos.mpr (parity h).positive
  apply (mul_le_mul_iff_right₀ hpos).mp
  exact (hw.scaled_square t).trans (hk.trans (le_of_eq (by ring)))

end SeedCore.V5.Slab
