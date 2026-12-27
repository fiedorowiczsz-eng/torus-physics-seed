import SeedCore.V5.Sector.OnsetScalar
import SeedCore.V5.Sector.OnsetSource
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

def excess (z : ℝ → RState) (x : Site) (t : ℝ) := (z t).2.2.1 x - 1

variable {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RState}

theorem gain_two (hv : vacuum c) (hz : Solves c b q z) (h₀ : z 0 = launch)
    {k : ℕ} (ht : ∀ x, Jet (excess z x) k 0) (x : Site) {a : ℝ}
    (hy : Jet (driveY c b z x) k a) :
    Jet (excess z x) (k+2) ((-a) / (k+1 : ℕ) / (k+2 : ℕ)) := by
  obtain ⟨_,hf,hm⟩ := (solves_iff _ _ _ _).mp hz
  have hl := Jet.laplacian (φ := fun t => (z t).2.2.1) ht x
  have hs := Jet.restoring (f := fun t => (z t).2.2.1 x) hv (ht x) (hf 0 x).continuousAt
  have hg := (hl.sub hs).sub hy
  rw [sub_zero,zero_sub] at hg
  exact hg.second (f := fun t => (z t).2.2.1 x) (v := fun t => (z t).2.2.2 x)
    (fun t => hf t x) (fun t => hm t x) (by rw [h₀]; rfl) (by rw [h₀]; rfl)

theorem delayed (hm : c.m = 0) (hr : c.r = 0) (hv : vacuum c)
    (hz : Solves c b q z) (h₀ : z 0 = launch) (x : Site) :
    Jet (excess z x) 6 (c.gY^2*q^2*occupied x/15) := by
  have hj := driveY_jet hm hr hz h₀
  have h₁ (y : Site) : Jet (excess z y) 0 0 := by
    have hh := ((solves_iff _ _ _ _).mp hz).2.1 0 y
    have he := Jet.of_continuous (f := excess z y) (hh.continuousAt.sub continuousAt_const)
    rw [show excess z y 0 = 0 by simp [excess,h₀,launch]] at he
    exact he
  have h₂ (y : Site) : Jet (excess z y) 2 0 := by
    simpa only [neg_zero,zero_div] using
      gain_two hv hz h₀ h₁ y ((hj y).weaken (k := 2) |>.weaken (k := 0))
  have h₄ (y : Site) : Jet (excess z y) 4 0 := by
    simpa only [neg_zero,zero_div] using gain_two hv hz h₀ h₂ y ((hj y).weaken (k := 2))
  have hh := gain_two hv hz h₀ h₄ x (hj x)
  convert hh using 1
  norm_num
  ring

theorem delayed_strict (hm : c.m = 0) (hr : c.r = 0) (hv : vacuum c)
    (hy : c.gY ≠ 0) (hq : q ≠ 0) (hz : Solves c b q z) (h₀ : z 0 = launch) :
    (∀ x, driveY c b z x 0 = 0) ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), driveY c b z 0 t < 0 ∧ 1 < (z t).2.2.1 0 ∧
      SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (z t).2.1.1 2 0 0 ≠ 0) := by
  constructor
  · intro x
    rw [driveY_eq hm hr hz h₀,(neutral_initial b h₀ x).2.1,mul_zero]
  · have hs := driveY_jet hm hr hz h₀ 0
    have hf := delayed hm hr hv hz h₀ 0
    simp [occupied] at hs hf
    have hp : 0 < c.gY^2*q^2/15 := by positivity
    have hn : -(2*c.gY^2*q^2) < 0 := by
      have hh : 0 < 2*c.gY^2*q^2 := by positivity
      linarith
    unfold Jet at hs hf
    filter_upwards [hs.eventually (gt_mem_nhds hn),hf.eventually (lt_mem_nhds hp),
      quadratic_punctured (neg_ne_zero.mpr hq) (flux_jet hz h₀),self_mem_nhdsWithin]
      with t ht hu hw ht₀
    change t ≠ 0 at ht₀
    have ht4 : driveY c b z 0 t < 0 := by
      have hh := (div_lt_iff₀ (show 0 < t ^ 4 by positivity)).mp ht
      rwa [zero_mul] at hh
    have ht6 := (div_pos_iff_of_pos_right (show 0 < t ^ 6 by positivity)).mp hu
    exact ⟨ht4,sub_pos.mp ht6,hw.2⟩

end SeedCore.V5.Onset
