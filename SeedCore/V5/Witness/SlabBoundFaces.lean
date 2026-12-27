import SeedCore.V5.Witness.SlabBoundReplicas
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

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (halfBranch capEnergy capMagnetic)
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {v q : ℝ}
  {c : Couplings} {b : Mode} {z : ℝ → Duo n}

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)

theorem face_square (a : Plane) (i j : Fin 3) (x : Site) :
    flux (sheet a) i j x ^ 2 ≤ flux (sheet a) 2 0 x ^ 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [flux,sheet,after_one,after_two,sq_nonneg]
  ring_nf
  exact le_rfl

theorem all_faces (hw : Launch h c b q v z) (hy : c.gY = 0)
    (hv : RadialU.vacuum c) (t : ℝ) (i j : Fin 3) (x : Sites n) :
    flux (z t).1.2.1 i j x ^ 2 ≤ signal (z t)^2 := by
  rw [← hw.flux_square t x]
  obtain ⟨w,he⟩ := slab_shape hw hy hv t
  rw [he]
  change flux ((parity h).edge (sheet w.2.1)) i j x ^ 2 ≤
    flux ((parity h).edge (sheet w.2.1)) 2 0 x ^ 2
  rw [Cover.flux_site,Cover.flux_site]
  exact face_square _ _ _ _

/-- This sufficient bound uses only the single-axis spectral radius 1
of the reduced massless Dirac mode. It is independent of lattice size. -/
theorem inside (hm : c.m = 0) (hr : c.r = 0) (hy : c.gY = 0)
    (hv : RadialU.vacuum c) (hw : Launch h c b q v z)
    (hs : 4 * q^2 * (v^2/2 + 2) ≤ pi^2) (t : ℝ) : halfBranch q (z t).1.2.1 := by
  intro i j x
  have hf := (all_faces hw hy hv t i j x).trans (cost_bound hm hr hy hv hw t)
  have he := mul_le_mul_of_nonneg_left hf (sq_nonneg q)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  linarith only [he,hs]

end SeedCore.V5.Slab
