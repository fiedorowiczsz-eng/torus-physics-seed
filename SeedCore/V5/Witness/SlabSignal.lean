import SeedCore.V5.Witness.SlabEnergy
import SeedCore.V5.Witness.UniPulse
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

open Filter Topology
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)

def seedMatter : Amp := fun x => ((occupied x : ℂ),0)
def datum (B : ℝ) : Variables := (seedMatter,pulse B,0)
def induction (w : Variables) : ℝ := flux (sheet w.2.1) 2 0 0
def rate (w : Variables) : ℝ := -w.2.2 0 + w.2.2 (after 0 0)
def drive (r q : ℝ) (w : Variables) : ℝ :=
  J r q w.2.1 w.1 0 - J r q w.2.1 w.1 (after 0 0)

theorem datum_flux (B : ℝ) : induction (datum B) = B := pulse_flux B

theorem initial_pop : (∑ x, diracDensity (up seedMatter x)) = 1 := by
  have he (x : Site) : diracDensity (up seedMatter x) = occupied x := by
    by_cases h : x = 0 <;> simp [up,plus,seedMatter,occupied,h,diracDensity,normSq]
  simp only [he,occupied_sum]

theorem charge_layers (r q : ℝ) (x : Site) :
    J r q (pulse 0) seedMatter x = -2 * q * occupied x := by
  by_cases hx : x = 0
  · subst x
    simp [J,twoSpeciesCurrent,pulse_zero,sheet_zero,up,plus,flip,rev,seedMatter,occupied,
      diracWilsonCurrent,diracCurrent,chiralLinkCurrent,wilsonLinkCurrent,after_two,pauli,
      linearStep,gridLink,fourierPhase,pairInner]
    ring
  · simp [J,twoSpeciesCurrent,up,plus,flip,rev,seedMatter,occupied,hx,diracWilsonCurrent,
      diracCurrent,chiralLinkCurrent,wilsonLinkCurrent,pairInner]

theorem initial_drive (r q : ℝ) : drive r q (datum 0) = -2 * q := by
  simp [drive,datum,charge_layers,occupied,shifted_ne]

theorem drive_flux (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) :
    flux (currentR (duo c b q) (atRest w).1) 2 0 0 = drive c.r q w := by
  have he : currentR (duo c b q) (atRest w).1 = sheet (J c.r q w.2.1 w.1) := by
    funext j x
    rw [net_current,full_source]
  rw [he,sheet_flux,drive]

theorem flux_velocity {m r q : ℝ} {w : ℝ → Variables} (hw : Dynamics m r q w) (t : ℝ) :
    HasDerivAt (fun s => induction (w s)) (rate (w t)) t := by
  have ha := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (hw t)).2).1
  simp only [induction,sheet_flux]
  refine ((hasDerivAt_pi.mp ha 0).sub (hasDerivAt_pi.mp ha (after 0 0))).congr_deriv ?_
  simp only [dv,Pi.neg_apply,sub_neg_eq_add,rate]

theorem field_equation {m r q : ℝ} {w : ℝ → Variables} (hw : Dynamics m r q w) (t : ℝ) :
    HasDerivAt (fun s => rate (w s)) (drive r q (w t) - 4 * induction (w t)) t := by
  have he := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp (hw t)).2).2
  refine ((hasDerivAt_pi.mp he 0).neg.add (hasDerivAt_pi.mp he (after 0 0))).congr_deriv ?_
  simp only [induction,sheet_flux,dv,drive,twoSites_twice]
  ring

/-- B''(0) = -2q independently of the mass and the Wilson coefficient.
The error is little-o of t² on both sides of zero. -/
theorem excitation_limit {m r q : ℝ} {w : ℝ → Variables}
    (hw : Dynamics m r q w) (h₀ : w 0 = datum 0) :
    Tendsto (fun t => induction (w t) / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-q)) := by
  refine quadratic_limit (dB := fun u => rate (w u)) (flux_velocity hw) ?_ ?_ ?_
  · rw [h₀,datum_flux]
  · simp [h₀,datum,rate]
  · refine (field_equation hw 0).congr_deriv ?_
    rw [h₀,initial_drive,datum_flux]
    ring

theorem matter_nonzero {m r q : ℝ} {w : ℝ → Variables} {B : ℝ}
    (hw : Dynamics m r q w) (h₀ : w 0 = datum B) (t : ℝ) :
    (∑ x, diracDensity (up (w t).1 x)) = 1 ∧
    (∑ x, diracDensity (up (flip (w t).1) x)) = 1 ∧
      up (w t).1 ≠ 0 ∧ up (flip (w t).1) ≠ 0 := by
  have hx := massive_norms hw t
  rw [h₀] at hx
  have hp := hx.1.trans initial_pop
  have hd := hx.2.trans initial_pop
  refine ⟨hp,hd,?_,?_⟩
  · intro h
    simp [h,diracDensity,normSq] at hp
  · intro h
    simp [h,diracDensity,normSq] at hd

end SeedCore.V5.Slab
