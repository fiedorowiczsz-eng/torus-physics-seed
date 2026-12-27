import SeedCore.V5.Sector.OnsetSheet
import SeedCore.V5.Witness.SlabSignal
import SeedCore.V5.Sector.OnsetJet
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

def launch : RState := ((up seedMatter,up (flip seedMatter)),(0,0),1,0)

def pos (z : ℝ → RState) (x : Site) (t : ℝ) : SeedPair := spinProjection (z t).1.1 x
def neg (z : ℝ → RState) (x : Site) (t : ℝ) : SeedPair := spinProjection (z t).1.2 x
def potential (z : ℝ → RState) (x : Site) (t : ℝ) : ℝ := (z t).2.1.1 2 x
def angle (q : ℝ) (z : ℝ → RState) (x : Site) (t : ℝ) : ℝ :=
  Real.sin (q * potential z x t)

theorem restrict_launch : restrictSheet launch = launch := by
  simp only [restrictSheet,launch,Pi.zero_apply,sheet_zero]
  rfl

theorem project_deriv {v : ℝ → DiracSpinor} {w : SeedPair} {t : ℝ}
    (h : HasDerivAt v (plus w) t) :
    HasDerivAt (fun s => ((v s).1.1,(v s).2.1)) w t := by
  obtain ⟨hl,hr⟩ := (derivative_prod_iff _ _ _).mp h
  exact ((derivative_prod_iff _ _ _).mp hl).1.prodMk ((derivative_prod_iff _ _ _).mp hr).1

variable {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RState}

theorem projected (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) (t : ℝ) :
    HasDerivAt (pos z x) (waveRate b (angle q z x t)
      (c.gY * (z t).2.2.1 x) (pos z x t)) t ∧
    HasDerivAt (neg z x) (waveRate b (-angle q z x t)
      (-(c.gY * (z t).2.2.1 x)) (neg z x t)) t := by
  obtain ⟨⟨hp,hd,_⟩,_⟩ := (solves_iff _ _ _ _).mp hz
  have he := stays hm hr hz (by rw [h₀,restrict_launch]) t
  have hv := hp t x
  have hw := hd t x
  dsimp only at hv hw
  conv at hv => arg 2; rw [← he]
  conv at hw => arg 2; rw [← he]
  simp only [restrictSheet,hm,hr,sheet_matter,neg_mul,Real.sin_neg,neg_neg] at hv hw
  exact ⟨project_deriv hv,project_deriv hw⟩

theorem current_at_start (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) :
    HasDerivAt (fun t => -(z t).2.1.2 2 x) (-2 * q * occupied x) 0 := by
  have he := ((solves_iff _ _ _ _).mp hz).1.2.2.2 0 2 x
  have hj := charge_layers c.r q x
  rw [pulse_zero,Slab.J,sheet_zero] at hj
  refine he.neg.congr_deriv ?_
  simp only [h₀,launch,magnetic_zero,zero_sub,neg_neg,hj]

theorem potential_jet (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) :
    Jet (potential z x) 2 (-q * occupied x) := by
  have ha := ((solves_iff _ _ _ _).mp hz).1.2.2.1
  refine quadratic_limit (dB := fun u => -(z u).2.1.2 2 x)
    (fun t => ha t 2 x) ?_ ?_ ?_
  · simp [potential,h₀,launch]
  · simp [h₀,launch]
  · exact (current_at_start hz h₀ x).congr_deriv (by ring)

theorem angle_jet (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) :
    Jet (angle q z x) 2 (-q^2 * occupied x) := by
  have hh : ContinuousAt (potential z x) 0 :=
    (((solves_iff _ _ _ _).mp hz).1.2.2.1 0 2 x).continuousAt
  have hj := ((potential_jet hz h₀ x).scale q).sin
     (continuousAt_const.mul hh) (by simp [potential,h₀,launch])
  rw [show q * (-q * occupied x) = -q^2 * occupied x by ring] at hj
  exact hj

theorem flux_jet (hz : Solves c b q z) (h₀ : z 0 = launch) :
    Jet (fun t => SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux
      (z t).2.1.1 2 0 0) 2 (-q) := by
  have hj := (potential_jet hz h₀ 0).sub (potential_jet hz h₀ (after 0 0))
  simp [occupied,shifted_ne] at hj
  refine hj.congr fun t => ?_
  simp [potential,SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,after_two]
  ring

end SeedCore.V5.Onset
