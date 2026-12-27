import SeedCore.V5.Witness.PullGridPeriod
import SeedCore.V5.Unification.UniFlavour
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

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

/-- The spatial period is 4 × 3 × 3. No self-links, no two-site directions. -/
abbrev Pt := Sites box
def band (x : Pt) : Bool := decide ((x 0).val % 2 = 0)
def side (x : Pt) : ℝ := if band x then 1 else -1
def stripe (a : ℝ) : LinkArray box := fun j x => if j = 2 then a * side x else 0

@[simp] theorem band_zero : band 0 = true := rfl
@[simp] theorem side_zero : side 0 = 1 := rfl

theorem band_next (x : Pt) : band (after 0 x) = !(band x) := by
  have he : ∀ k : Fin (box 0),
      decide ((k + 1).val % 2 = 0) = !decide (k.val % 2 = 0) := by decide
  simpa only [band,after,Function.update_self] using he (x 0)

theorem band_prev (x : Pt) : band (before 0 x) = !(band x) := by
  have h := band_next (before 0 x)
  rw [after_before] at h
  rw [h,Bool.not_not]

@[simp] theorem side_next (x : Pt) : side (after 0 x) = -side x := by
  simp only [side,band_next]
  cases band x <;> simp

@[simp] theorem side_prev (x : Pt) : side (before 0 x) = -side x := by
  simp only [side,band_prev]
  cases band x <;> simp

@[simp] theorem band_y (x : Pt) : band (after 1 x) = band x := by
  simp [band,after]
@[simp] theorem band_y' (x : Pt) : band (before 1 x) = band x := by
  simp [band,before]
@[simp] theorem band_z (x : Pt) : band (after 2 x) = band x := by
  simp [band,after]
@[simp] theorem band_z' (x : Pt) : band (before 2 x) = band x := by
  simp [band,before]

@[simp] theorem side_y (x : Pt) : side (after 1 x) = side x := by simp [side]
@[simp] theorem side_y' (x : Pt) : side (before 1 x) = side x := by simp [side]
@[simp] theorem side_z (x : Pt) : side (after 2 x) = side x := by simp [side]
@[simp] theorem side_z' (x : Pt) : side (before 2 x) = side x := by simp [side]

@[simp] theorem stripe_zero : stripe 0 = 0 := by
  funext j x
  simp [stripe]

theorem div_zero (a : ℝ) : divergence (stripe a) = 0 := by
  funext x
  simp [divergence,diff,stripe]

theorem field (a : ℝ) (x : Pt) : flux (stripe a) 2 0 x = 2 * a * side x := by
  simp [flux,stripe]
  ring

theorem magnet (a : ℝ) : magnetic (stripe a) = stripe (4*a) := by
  funext j x
  fin_cases j <;> simp [magnetic,coDiv,Fin.sum_univ_three,diff,flux,stripe]
  ring

end SeedCore.V5.Twist
