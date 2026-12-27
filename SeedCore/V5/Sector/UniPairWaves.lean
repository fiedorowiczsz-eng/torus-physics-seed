import SeedCore.V5.Sector.UniPairPulse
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

namespace SeedCore.V5.Counterflow

open SeedCore.V5.Product SeedCore.V5.Slab SeedCore.V5.LightU SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter Topology

variable {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RState}

open SeedCore.V5.PullGrid

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Pullback gives the same frozen response for both Yukawa operators on
every torus admitting the alternating sheet, including grids without loops. -/
theorem balanced_wave (h : Even (n 0)) (c : Couplings) (b : Mode) (q : ℝ)
    (hm : c.m = 0) (hr : c.r = 0) (hv : vacuum c) (F W : ℝ) :
    ∃! r, BalancedWave c b q h F W r := by
  obtain ⟨z,⟨hi,hz⟩,_⟩ := radial_global c b q (prepared F W) 0
  have hp := persists hm hr hz (by rw [hi,prepared_project])
  have hs := (parity h).solves_iff c b q z |>.mpr hz
  have hc := (parity h).certify_radial hz 0
  rw [hi] at hc
  let r := (parity h).radial ∘ z
  have h₀ : r 0 = (parity h).radial (prepared F W) := congrArg (parity h).radial hi
  have hw (t : ℝ) :
      flux (r t).2.1.1 2 0 0 = F * Real.cos (2*t) + W * Real.sin (2*t) := by
    change flux ((parity h).edge (z t).2.1.1) 2 0 0 = _
    rw [Cover.flux_site,parity_zero]
    exact signal_start hr hz hp hi t
  refine ⟨r,⟨h₀,hs,hc,fun t => lock_in_fix _,?_,?_,?_,?_,hw,?_,quarter (r := r) (q := q) hw⟩,?_⟩
  · intro t
    change Law (quartet c b q) (toWorld ((parity h).radial (z t)))
    rw [Cover.toWorld_radial,Cover.law_iff]
    exact (cancel c b q (z t) (hp t)).1
  · intro t
    obtain ⟨hv',he'⟩ := frozen_response hv hz hp hi t
    change (parity h).node (z t).2.2.1 = 1 ∧ (parity h).node (z t).2.2.2 = 0
    rw [hv',he']
    exact ⟨rfl,rfl⟩
  · intro t x
    obtain ⟨ho,hd,he,hf⟩ := (cancel c b q _ (hp t)).2.1 ((parity h).site x)
    have hh := populated hm hr hz hp hi ((parity h).site x) t
    simp only [r,Function.comp_apply,Cover.radial,Cover.node]
    exact ⟨ho,hh,hd.symm.trans hh,he,hf⟩
  · intro t
    funext j x
    change twoSpeciesCurrent c.r q ((parity h).edge (z t).2.1.1)
      ((parity h).node (z t).1.2) ((parity h).node (z t).1.1) j x = 0
    rw [Cover.twoCurrent_site,hr,(cancel c b q _ (hp t)).2.2]
    rfl
  · rintro rfl
    simp only [r,Function.comp_apply,Cover.radial,Cover.node,parity_zero]
    exact exchange hm hr hz hp hi
  · intro s h'
    exact (radial_global c b q ((parity h).radial (prepared F W)) 0).unique
      ⟨h'.start,h'.radial⟩ ⟨h₀,hs⟩

end SeedCore.V5.Counterflow
