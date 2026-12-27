import SeedCore.V5.Witness.PullGridBounds
import SeedCore.V5.Witness.PullGridRates
import SeedCore.V5.Witness.PullGridCompanion
import SeedCore.V5.Witness.PullGridDescent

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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- A single certificate collecting both embeddings and the precise
distinction between the two kinds of alignment. All data are stated on
the target lattice. The descent field also identifies its unique factor. -/
structure ReplicatedLaunch (h : Even (n 0)) (c : Couplings) (b : Mode)
    (q v : ℝ) (z : ℝ → Duo n) : Prop extends Launch h c b q v z where
  four : CompanionPair c b q (start h v) z
  initial_aligned : ∀ i, Aligned c b q i (z 0)
  aligned_iff : ∀ i, (∀ t, Aligned c b q i (z t)) ↔ c.m = 0 ∧ c.r = 0
  departure : c.m ≠ 0 ∨ c.r ≠ 0 → ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, ¬Aligned c b q i (z t)
  bound : ∀ t x, flux (z t).1.2.1 2 0 x ^ 2 ≤ v^2 / 2 + 2 * (|c.m| + 3 + 6 * |c.r|)
  descent : ∃! y, y 0 = Slab.atRest (Slab.kick v) ∧ LocalSystem (duo c b q) y ∧
    (parity h).world ∘ y = z

/-- All conclusions, including the spatial period and the companion
motion, follow from the full equations and the state at a single time. -/
theorem replicated_iff (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) (z : ℝ → Duo n) :
    ReplicatedLaunch h c b q v z ↔ z 0 = start h v ∧ Motion (duo c b q) z := by
  constructor
  · intro hz
    exact ⟨hz.pair.certified.start, hz.pair.certified.evolves⟩
  · rintro ⟨hi, hm⟩
    have hh := launch h c b q v hy hv
    rw [hh.pair.certified.unique z hi hm]
    refine ⟨hh, hh.companion_pair hy hv, ?_, alignment_iff h c b q v,
      individual_departure h c b q v, hh.uniform_flux,
      (parity h).descend hh.pair.certified.local_eq hh.pair.certified.start⟩
    rw [hh.pair.certified.start]
    exact aligned_start h c b q v

theorem replicated (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ReplicatedLaunch h c b q v (path h c q v) := by
  have hc := (launch h c b q v hy hv).pair.certified
  exact (replicated_iff h c b q v hy hv _).mpr ⟨hc.start, hc.evolves⟩

/-- Entry point for arbitrary even first side. The two existential
uniqueness claims concern unrestricted motions for each selected kick.
Uniqueness of the shooting velocity is deliberately not asserted. -/
theorem joint_witnesses (h : Even (n 0)) (c : Couplings) (b : Mode) {q : ℝ}
    (B : ℝ) (hq : q ≠ 0) (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    (∃! z, ReplicatedLaunch h c b q 0 z ∧ Excitation h c b q z) ∧
    ∃ v, |v - 2*B| ≤ Slab.width c.r q ∧
      ∃! z, ReplicatedLaunch h c b q v z ∧ signal (z (pi/4)) = B ∧
        (2*pi < |q*B| → Outside q (z (pi/4)).1.2.1) ∧
        (Slab.width c.r q < |2*B| → (z 0).2.2 ≠ 0) := by
  obtain ⟨hc, v, hd, hz, he, _⟩ := witnesses h c b B hq hy hv
  refine ⟨⟨path h c q 0, ⟨replicated h c b q 0 hy hv, hc⟩, ?_⟩,
    v, hd, path h c q v, ⟨replicated h c b q v hy hv, he, ?_, needs_electric hz hy hv he⟩, ?_⟩
  · intro y hY
    exact hc.launch.pair.certified.unique y hY.1.pair.certified.start hY.1.pair.certified.evolves
  · intro hB
    rw [← he] at hB
    exact above_full_turn (i := 2) (j := 0) (x := 0) hB
  · intro y hY
    exact hz.pair.certified.unique y hY.1.pair.certified.start hY.1.pair.certified.evolves


/-- In a launch with an electric kick, subtracting its exact linear term
leaves the same signed quadratic response as at zero initial E. -/
theorem Launch.after_linear {h : Even (n 0)} {c : Couplings} {b : Mode} {q v : ℝ}
    {z : ℝ → Duo n} (hz : Launch h c b q v z) :
    Tendsto (fun t => (signal (z t) - v*t) / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-q)) := by
  refine quadratic_limit (dB := fun t => signalRate (z t) - v) ?_ ?_ ?_ ?_
  · intro t
    exact ((hz.velocity t).sub ((hasDerivAt_id' t).const_mul v)).congr_deriv (by rw [mul_one])
  · rw [hz.signal_zero, mul_zero, sub_zero]
  · rw [hz.initial_rate, sub_self]
  · exact (hz.onset.2.sub_const v).congr_deriv (by ring)

/-- There is one punctured time interval for all lattice sizes, all
parallel faces, both modes and all full motions from the given data.
At v = 0 this gives simultaneous strict excitation from current alone. -/
theorem common_onset (c : Couplings) {q : ℝ} (v : ℝ) (hq : q ≠ 0)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ (l : Fin 3 → ℕ) [∀ a, NeZero (l a)]
      (hl : Even (l 0)) (b : Mode) (z : ℝ → Duo l),
      z 0 = start hl v → Motion (duo c b q) z →
        0 < -q * (signal (z t) - v*t) ∧
          ∀ x, flux (z t).1.2.1 2 0 x ≠ if (parity hl).site x = 0 then v*t else -(v*t) := by
  have ht := (launch box_even c .chiral q v hy hv).after_linear
  filter_upwards [quadratic_punctured (neg_ne_zero.mpr hq) ht] with t hs
  intro l _ hl b z hi hm
  have hz := launch hl c b q v hy hv
  rw [hz.pair.certified.unique z hi hm]
  have he : signal (path hl c q v t) = signal (path box_even c q v t) := by
    simp only [path, Function.comp_apply, signal_slab]
  rw [he]
  refine ⟨hs.1, fun x => ?_⟩
  rw [hz.pattern, he]
  split
  · exact sub_ne_zero.mp hs.2
  · exact fun hk => sub_ne_zero.mp hs.2 (neg_injective hk)

/-- A single shooting velocity works on all covers and in both modes.
The quantifier over lattice sizes is inside the existential for v. -/
theorem common_target (c : Couplings) (q B : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ∃ v, |v - 2*B| ≤ Slab.width c.r q ∧
      ∀ (l : Fin 3 → ℕ) [∀ a, NeZero (l a)] (hl : Even (l 0)) (b : Mode),
        ReplicatedLaunch hl c b q v (path hl c q v) ∧
        signal (path hl c q v (pi/4)) = B ∧
        (∀ x, flux (path hl c q v (pi/4)).1.2.1 2 0 x =
          if (parity hl).site x = 0 then B else -B) ∧
        (2*pi < |q*B| → Outside q (path hl c q v (pi/4)).1.2.1) ∧
        (Slab.width c.r q < |2*B| → (start hl v).2.2 ≠ 0) := by
  obtain ⟨v, hd, he⟩ := Slab.hit_target c.m c.r q B
  refine ⟨v, hd, ?_⟩
  intro l _ hl b
  have hz := replicated hl c b q v hy hv
  have hs : signal (path hl c q v (pi/4)) = B := by
    rw [path, Function.comp_apply, signal_slab]
    exact he
  refine ⟨hz, hs, fun x => ?_, ?_, ?_⟩
  · rw [hz.pattern, hs]
  · intro hB
    rw [← hs] at hB
    exact above_full_turn (i := 2) (j := 0) (x := 0) hB
  · rw [← hz.pair.certified.start]
    exact needs_electric hz.toLaunch hy hv hs

end SeedCore.V5.PullGrid
