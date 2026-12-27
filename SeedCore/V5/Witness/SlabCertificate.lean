import SeedCore.V5.Witness.SlabShooting
import SeedCore.V5.Witness.UniOutside
import SeedCore.V5.Unification.UniTrajectories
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

open Filter hiding join pi
open Topology
open Real (pi)

structure Massive (c : Couplings) (b : Mode) (q : ℝ) (s : Variables)
    (w : ℝ → Variables) : Prop where
  start : w 0 = s
  spin : Dynamics c.m c.r q w
  full : Certified (duo c b q) (atRest s) 0 (atRest ∘ w)
  both_gauss : ∀ t, Law (duo c b q) (atRest (w t))
  frozen_colour : ∀ t, (atRest (w t)).1.1.1 = (fun _ _ => 1) ∧
    (atRest (w t)).1.1.2 = (fun _ => fromSeed pole) ∧ (atRest (w t)).2.1 = 0
  projected : DiracMaxwellTwoSpecies c.m c.r q (fun t => up (flip (w t).1))
    (fun t => up (w t).1) (fun t => sheet (w t).2.1) (fun t => sheet (w t).2.2)
  joined : ∀ u, normSq u = 1 →
    embeddedJRMaxwell u c.m c.r 0 q (fun t => join u (up (w t).1) (up (flip (w t).1)))
      (fun t => sheet (w t).2.1) (fun t => sheet (w t).2.2)
  gauss_seed : ∀ u, normSq u = 1 → ∀ t,
    jrGauss u q 0 (join u (up (w t).1) (up (flip (w t).1)),
      sheet (w t).2.1,sheet (w t).2.2) = 0
  total : ∀ t, particles (duo c b q) (atRest (w t)) = 2
  nonzero : ∀ t, up (w t).1 ≠ 0 ∧ up (flip (w t).1) ≠ 0
  populations : ∀ t, (∑ x, diracDensity (up (w t).1 x)) = 1 ∧
    (∑ x, diracDensity (up (flip (w t).1) x)) = 1
  energy_match : ∀ t, energy (duo c b q) (atRest (w t)) =
      twoSpeciesTotalEnergy c.m c.r q (up (flip (w t).1)) (up (w t).1)
        (sheet (w t).2.1) (sheet (w t).2.2)

theorem massive_of (c : Couplings) (b : Mode) (q : ℝ) {s : Variables}
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1)
    (hn : ∑ x, diracDensity (up s.1 x) = 1)
    {w : ℝ → Variables} (hw : Dynamics c.m c.r q w) (h₀ : w 0 = s) :
    Massive c b q s w := by
  have hc : Certified (duo c b q) (atRest s) 0 (atRest ∘ w) :=
    certify (congrArg atRest h₀) (full_motion c b q hy hv hw) (fun t => legal _)
  have he (t : ℝ) := massive_norms hw t
  have hz : (∑ x, diracDensity (up (w 0).1 x)) = 1 := by rw [h₀]; exact hn
  refine ⟨h₀,hw,hc,fun _ => exact_law _ _ _ _,fun _ => ⟨rfl,rfl,rfl⟩,
    two_species hw,fun _ hu => old_equation hw hu,?_,?_,?_,
    fun t => ⟨(he t).1.trans hz,(he t).2.trans hz⟩,
    fun _ => massive_energy _ _ _ _ hy hv⟩
  · intro u hu t
    funext x
    simp only [jrGauss,join,jrChargeDensity_mix hu,sheet_div,Pi.zero_apply,mul_zero,
      up,flip,(scalar_density _).2,sub_self]
  · intro t
    rw [massive_particles,(he t).1,hz,mul_one]
  · intro t
    have hp := (he t).1.trans hz
    have hd := (he t).2.trans hz
    constructor
    · intro h
      simp [h,diracDensity,normSq] at hp
    · intro h
      simp [h,diracDensity,normSq] at hd

theorem massive_family (c : Couplings) (b : Mode) (q B : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ∃! w : ℝ → Variables, Massive c b q (datum B) w ∧ induction (w 0) = B := by
  obtain ⟨w,⟨hs,hw⟩,hu⟩ := paired_global c.m c.r q (datum B)
  refine ⟨w,⟨massive_of c b q (s := datum B) hy hv initial_pop (w := w) hw hs,by rw [hs,datum_flux]⟩,?_⟩
  exact fun y h => hu _ ⟨h.1.start,h.1.spin⟩

theorem spontaneous (c : Couplings) (b : Mode) {q : ℝ} (hq : q ≠ 0)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ∃ w, Massive c b q (datum 0) w ∧ induction (w 0) = 0 ∧
      (atRest (w 0)).2.2 = 0 ∧ drive c.r q (w 0) = -2*q ∧
      Tendsto (fun t => induction (w t)/t^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-q)) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < -q * induction (w t) ∧ induction (w t) ≠ 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ induction (w t) ≠ 0) := by
  obtain ⟨w,⟨h,hf⟩,_⟩ := massive_family c b q 0 hy hv
  have ht := excitation_limit h.spin h.start
  exact ⟨w,h,hf,by rw [h.start]; exact sheet_zero,
    by rw [h.start,initial_drive],ht,quadratic_punctured (neg_ne_zero.mpr hq) ht,
    quadratic_immediate (neg_ne_zero.mpr hq) ht⟩

theorem prescribed_later (c : Couplings) (b : Mode) (q B : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ∃ v w, Massive c b q (kick v) w ∧ |v - 2*B| ≤ width c.r q ∧
      (atRest (w 0)).1.2.1 = 0 ∧ induction (w 0) = 0 ∧
      drive c.r q (w 0) = -2*q ∧ induction (w (pi/4)) = B ∧
      (2*pi < |q*B| → Outside q ((atRest (w (pi/4))).1.2.1)) := by
  obtain ⟨v,hv',he⟩ := hit_target c.m c.r q B
  let w := evolve c.m c.r q (kick v)
  have h₀ : w 0 = kick v := evolve_zero _ _ _ _
  have hx : induction (w (pi/4)) = B := he
  refine ⟨v,w,massive_of c b q (s := kick v) hy hv initial_pop (w := w) (evolve_dynamics c.m c.r q (kick v)) h₀,hv',
    by rw [h₀]; exact sheet_zero,by rw [h₀]; exact (launch_velocity _).1,
    by rw [h₀,launch_charge],hx,?_⟩
  intro hh
  rw [← hx] at hh
  exact above_full_turn (A := sheet (w (pi/4)).2.1) (i := 2) (j := 0) (x := 0) hh

end SeedCore.V5.Slab
