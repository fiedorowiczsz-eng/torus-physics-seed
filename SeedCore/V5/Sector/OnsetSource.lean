import SeedCore.V5.Sector.OnsetMotion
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

def transverse (b : Mode) (z : ℝ → RState) (x : Site) (t : ℝ) :=
  massY b (pos z x t) + massY b (neg z x t)

def imbalance (b : Mode) (z : ℝ → RState) (x : Site) (t : ℝ) :=
  massX b (pos z x t) - massX b (neg z x t)

def driveY (c : Couplings) (b : Mode) (z : ℝ → RState) (x : Site) (t : ℝ) :=
  RadialU.source c b ((z t).1.1 x) ((z t).1.2 x)

variable {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RState}

theorem launched_matter (h₀ : z 0 = launch) (x : Site) :
    pos z x 0 = seedMatter x ∧ neg z x 0 = rev (seedMatter x) := by
  rw [pos,neg,h₀]
  exact ⟨rfl,rfl⟩

theorem neutral_initial (b : Mode) (h₀ : z 0 = launch) (x : Site) :
    transverse b z x 0 = 0 ∧ imbalance b z x 0 = 0 ∧
    massZ (pos z x 0) = occupied x ∧ massZ (neg z x 0) = -occupied x := by
  obtain ⟨hp,hd⟩ := launched_matter h₀ x
  rw [transverse,imbalance,hp,hd]
  by_cases hx : x = 0 <;> cases b <;>
    simp [seedMatter,occupied,hx,rev,massY,massX,massZ,mixX,mixY]

theorem transverse_jet (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) :
    Jet (transverse b z x) 1 (-4*c.gY*occupied x) := by
  obtain ⟨hp,hd⟩ := projected hm hr hz h₀ x 0
  obtain ⟨ht,_,hpz,hdz⟩ := neutral_initial b h₀ x
  refine Jet.of_first (((observables hp).2.add (observables hd).2).congr_deriv ?_) ht
  rw [hpz,hdz]
  simp only [angle,potential,h₀,launch,Pi.zero_apply,mul_zero,Real.sin_zero,zero_mul,
    Pi.one_apply]
  ring

theorem imbalance_rate (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) (t : ℝ) :
    HasDerivAt (imbalance b z x) (-2 * (angle q z x t * transverse b z x t)) t := by
  obtain ⟨hp,hd⟩ := projected hm hr hz h₀ x t
  refine ((observables hp).1.sub (observables hd).1).congr_deriv ?_
  unfold transverse
  ring

theorem imbalance_jet (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) :
    Jet (imbalance b z x) 4 (-2*c.gY*q^2*occupied x) := by
  have hh := (((angle_jet hz h₀ x).mul (transverse_jet hm hr hz h₀ x)).scale (-2)).integrate
    (imbalance_rate hm hr hz h₀ x) (neutral_initial b h₀ x).2.1
  have hh' : -2 * (-q^2 * occupied x * (-4*c.gY*occupied x)) / (↑(2+1+1 : ℕ) : ℝ) =
      -2*c.gY*q^2*occupied x := by
    by_cases h : x = 0 <;> simp [occupied,h]
    ring
  rw [hh'] at hh
  exact hh

theorem driveY_eq (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) (t : ℝ) :
    driveY c b z x t = c.gY * imbalance b z x t := by
  have he := stays hm hr hz (by rw [h₀,restrict_launch]) t
  unfold driveY
  conv_lhs => rw [← he]
  simp only [RadialU.source,restrictSheet,up,expectation]
  rfl

theorem driveY_jet (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) :
    Jet (driveY c b z x) 4 (-2*c.gY^2*q^2*occupied x) := by
  have hh := ((imbalance_jet hm hr hz h₀ x).scale c.gY).congr
    (g := driveY c b z x) (fun t => (driveY_eq hm hr hz h₀ x t).symm)
  rw [show c.gY * (-2*c.gY*q^2*occupied x) = -2*c.gY^2*q^2*occupied x by ring] at hh
  exact hh

end SeedCore.V5.Onset
