import SeedCore.V5.Witness.PullGridSites
import SeedCore.V5.Witness.PullGridFields
import SeedCore.V5.Witness.PullGridMotion
import SeedCore.V5.Witness.PullGridV4
import SeedCore.V5.Witness.PullGridEnergy
import SeedCore.V5.Witness.PullGridPeriod
import SeedCore.V5.Witness.PullGridDescent
import SeedCore.V5.Witness.PullGridRadial
import SeedCore.V5.Witness.PullGridSlab
import SeedCore.V5.Witness.PullGridLaunch
import SeedCore.V5.Witness.PullGridWitness
import SeedCore.V5.Witness.PullGridProbe
import SeedCore.V5.Witness.PullGridRates
import SeedCore.V5.Witness.PullGridCompanion
import SeedCore.V5.Witness.PullGridBounds
import SeedCore.V5.Witness.PullGridJoint
import SeedCore.V5.Sector.RadialUStanding

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

open Filter hiding pi
open Topology
open Real (pi)
open SeedCore.V5.LightU (occupied shifted_ne)
open SeedCore.V5.RadialU

namespace Tests

/-! Exact checks, including negative statements and nonzero data. -/

def mass : Couplings := ⟨7/5, -2, 0, 3, -1, by norm_num⟩

theorem mass_vacuum : mass.lam = 0 ∨ mass.v^2 = 1 := Or.inr (by norm_num [mass])

theorem odd_obstruction : ¬Nonempty (Cover (fun _ => 3) twoSites) := by
  rw [parity_iff, even_iff_two_dvd]
  decide

theorem seam : (parity box_even).site (before 0 0) = after 0 0 ∧
    (parity box_even).site (after 0 0) = after 0 0 ∧
    after 0 (0 : Sites box) ≠ before 0 (0 : Sites box) := by
  rw [Cover.backward, Cover.forward, parity_zero, twoSites_before]
  exact ⟨rfl, rfl, (box_separated 0 0).2.2⟩

theorem genuine_squares (x : Sites box) :
    [x, after 2 x, after 2 (after 0 x), after 0 x].Nodup ∧ after 0 (after 0 x) ≠ x :=
  ⟨box_separated.face (by decide) x, box_not_two 0 x⟩

theorem switched_origin :
    ((shift 0 1).comp (parity box_even)).site 0 ≠ 0 := by
  change (parity box_even).site (advance 0 (0+1) 0) ≠ 0
  rw [advance_succ, advance_zero, Cover.forward, parity_zero]
  exact shifted_ne

/-- Replication cannot hide a local Gauss violation behind global neutrality. -/
def badField : Duo twoSites :=
  (((fun _ _ => 1, 0), 0, 0), 0, fun a x => if a = 0 then occupied x else 0)

theorem no_gauss_repair (b : Mode) (q : ℝ) :
    gaussR (duo mass b q) ((parity box_even).world badField) 0 = 1 ∧
    ¬Law (duo mass b q) ((parity box_even).world badField) := by
  have he : gaussR (duo mass b q) ((parity box_even).world badField) 0 = 1 := by
    rw [Cover.gaussR_site, parity_zero]
    simp [gaussR, badField, divergence, diff, twoSites_before, occupied, shifted_ne,
      jrDensity, diracDensity, normSq]
  exact ⟨he, fun h => one_ne_zero (he.symm.trans (h.2 _))⟩

theorem energy_eighteen (s : Duo twoSites) :
    energy (duo mass .scalar 3) ((parity box_even).world s) =
      18 * energy (duo mass .scalar 3) s := by
  rw [Cover.energy_world, box_degree]
  norm_num

theorem negative_charge :
    Excitation box_even mass .chiral (-2) (path box_even mass (-2) 0) :=
  current_only box_even mass .chiral (by norm_num) rfl mass_vacuum

theorem actual_positive_limit :
    Tendsto (fun t => flux (path box_even mass (-2) 0 t).1.2.1 2 0 0 / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
  simpa only [signal, neg_neg] using negative_charge.limit

theorem exact_repetitions (t : ℝ) :
    let s := path box_even mass (-2) 0 t
    (shift 0 2).world s = s ∧ (shift 0 1).world s ≠ s ∧
    (shift 2 1).world s = s ∧ particles (duo mass .chiral (-2)) s = 36 := by
  have hp := negative_charge.launch.periodic t
  refine ⟨(hp 0 2).mpr (by decide), mt (hp 0 1).mp (by decide),
    (hp 2 1).mpr (by decide), ?_⟩
  rw [negative_charge.launch.pair.total, box_degree]
  norm_num

theorem target_beyond :
    ∃ v, Launch box_even mass .scalar 3 v (path box_even mass 3 v) ∧
      signal (path box_even mass 3 v (pi/4)) = -3*pi ∧
      (path box_even mass 3 v 0).2.2 ≠ 0 ∧ Outside 3 (path box_even mass 3 v (pi/4)).1.2.1 := by
  obtain ⟨v, _, hz, he, _⟩ := prescribed box_even mass .scalar 3 (-3*pi) rfl mass_vacuum
  refine ⟨v, hz, he, needs_electric hz rfl mass_vacuum he ?_, ?_⟩
  · rw [abs_of_neg (by nlinarith [Real.pi_pos] : 2 * (-3*pi) < 0)]
    norm_num [Slab.width, Slab.ceilingJ, mass]
    linarith [Real.pi_pos]
  · apply above_full_turn (i := 2) (j := 0) (x := 0)
    change 2*pi < |3 * signal (path box_even mass 3 v (pi/4))|
    rw [he, abs_of_neg (by nlinarith [Real.pi_pos] : 3 * (-3*pi) < 0)]
    linarith [Real.pi_pos]

theorem same_field_quartet :
    CompanionPair mass .chiral (-2) (start box_even 0) (path box_even mass (-2) 0) :=
  negative_charge.launch.companion_pair rfl mass_vacuum

theorem individual_vs_sum :
    (∀ i, Aligned mass .chiral (-2) i (path box_even mass (-2) 0 0)) ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, ¬Aligned mass .chiral (-2) i (path box_even mass (-2) 0 t)) ∧
    (∀ t, singletCurrent mass .chiral (-2) (path box_even mass (-2) 0 t)) := by
  refine ⟨?_, individual_departure _ _ _ _ _ (Or.inr (by norm_num [mass])),
    negative_charge.launch.pair.cancellation⟩
  rw [negative_charge.launch.pair.certified.start]
  exact aligned_start _ _ _ _ _

theorem no_hopping_alignment (b : Mode) (i : Fin 2) :
    ∀ t, Aligned (zeroMass 0 (by norm_num)) b 1 i
      (path box_even (zeroMass 0 (by norm_num)) 1 7 t) :=
  (alignment_iff _ _ _ _ _ _).mpr ⟨rfl,rfl⟩

/-- Nonzero Yukawa, spatially nonconstant standing radial wave on genuine
plaquettes. This is separate from the zero-Yukawa magnetic examples. -/
def wave : Couplings := ⟨0, 0, 2, 0, 1, by norm_num⟩

theorem standing_wave (b : Mode) :
    LocalSystem (quartet wave b 3) ((parity box_even).world ∘ Standing.path wave b) ∧
    (∀ t, Law (quartet wave b 3) ((parity box_even).world (Standing.path wave b t))) ∧
    (∀ x, (parity box_even).node (Standing.radius wave.gY (pi/2)) x ≠
      (parity box_even).node (Standing.radius wave.gY 0) x) :=
  ⟨((parity box_even).local_iff _ _).mpr (Standing.local_solution (Or.inr rfl) rfl rfl 3),
    fun t => ((parity box_even).law_iff _ _).mpr (Standing.neutral wave b 3 t).1,
    fun x => Standing.nonconstant (g := wave.gY) (by norm_num [wave]) ((parity box_even).site x)⟩

theorem descent_check :
    ∃! y, y 0 = Slab.atRest (Slab.kick 0) ∧ LocalSystem (duo mass .chiral (-2)) y ∧
      (parity box_even).world ∘ y = path box_even mass (-2) 0 :=
  (parity box_even).descend negative_charge.launch.pair.certified.local_eq
    negative_charge.launch.pair.certified.start


/-- The Wilson probe still detects loss of individual alignment at m = −r. -/
theorem tuned_mass :
    let c : Couplings := ⟨-1, 1, 0, 0, 1, by norm_num⟩
    HasDerivAt (fun t => component c .chiral 3 0 (path box_even c 3 0 t) 0 0 (probe 0)) 2 0 ∧
    HasDerivAt (fun t => component c .chiral 3 0 (path box_even c 3 0 t) 1 0 (probe 1)) 0 0 := by
  intro c
  constructor
  · exact (probe_deriv box_even c .chiral 3 0 (a := 0) (by decide)).congr_deriv
      (by norm_num [c])
  · exact (probe_deriv box_even c .chiral 3 0 (a := 1) (by decide)).congr_deriv
      (by norm_num [c])

theorem uniform_negative_test (t : ℝ) (x : Sites box) :
    flux (path box_even mass (-2) 0 t).1.2.1 2 0 x ^ 2 ≤ 164/5 := by
  have hh := negative_charge.uniform_flux t x
  norm_num [mass] at hh
  exact hh

theorem zero_initial_energy : energy (duo mass .chiral (-2)) (start box_even 0) = 0 := by
  have hh := negative_charge.launch.initial_energy
  rw [negative_charge.launch.pair.certified.start] at hh
  simpa using hh


theorem unique_combined :
    ∃! z, ReplicatedLaunch box_even mass .chiral (-2) 0 z ∧
      Excitation box_even mass .chiral (-2) z :=
  (joint_witnesses box_even mass .chiral (q := -2) pi (by norm_num) rfl mass_vacuum).1

def standingState (b : Mode) (t : ℝ) : RadialState twoSites :=
  ((Standing.plus wave b t, Standing.minus wave b t), (0,0),
    Standing.radius wave.gY t, Standing.velocity wave.gY t)

theorem standing_certificate (b : Mode) :
    Certified (quartet wave b 3) ((parity box_even).world (Standing.path wave b 0))
      0 ((parity box_even).world ∘ Standing.path wave b) := by
  have hh : Onset.Solves wave b 3 (standingState b) :=
    (Onset.solves_iff _ _ _ _).mpr (Standing.system (Or.inr rfl) rfl rfl 3)
  exact (parity box_even).certify_radial hh 0


/-- One velocity hits the same signed value on 36 and 216 sites, with
opposite mode choices. Both lattices have genuine square faces. -/
theorem one_velocity :
    ∃ v, ReplicatedLaunch box_even mass .chiral 3 v (path box_even mass 3 v) ∧
      signal (path box_even mass 3 v (pi/4)) = -3*pi ∧
      ∃ (h : Even ((fun _ : Fin 3 => 6) 0)),
        ReplicatedLaunch (n := fun _ => 6) h mass .scalar 3 v
          (path (n := fun _ => 6) h mass 3 v) ∧
        signal (path (n := fun _ => 6) h mass 3 v (pi/4)) = -3*pi := by
  obtain ⟨v, _, ht⟩ := common_target mass 3 (-3*pi) rfl mass_vacuum
  have hb := ht box box_even .chiral
  have h : Even (6 : ℕ) := ⟨3,rfl⟩
  have hc := ht (fun _ => 6) h .scalar
  exact ⟨v, hb.1, hb.2.1, h, hc.1, hc.2.1⟩

theorem single_time_interval :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ (l : Fin 3 → ℕ) [∀ a, NeZero (l a)]
      (hl : Even (l 0)) (b : Mode) (z : ℝ → Duo l),
      z 0 = start hl 0 → Motion (duo mass b (-2)) z →
        ∀ x, flux (z t).1.2.1 2 0 x ≠ 0 := by
  filter_upwards [common_onset mass (q := -2) 0 (by norm_num) rfl mass_vacuum] with t ht
  intro l _ hl b z hi hm x
  simpa using (ht l hl b z hi hm).2 x

theorem driven_limit :
    Tendsto (fun t => (signal (path box_even mass 3 7 t) - 7*t) / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-3)) :=
  (launch box_even mass .scalar 3 7 rfl mass_vacuum).after_linear

end Tests

end SeedCore.V5.PullGrid
