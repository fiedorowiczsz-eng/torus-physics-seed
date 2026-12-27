import SeedCore.V5.Witness.PullGridLaunch
import SeedCore.V5.Witness.UniOutside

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

open SeedCore.V5.Slab SeedCore.V5.LightU

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

open Filter hiding pi
open Topology
open Real (pi)

/-!
Two kinds of launch. The first has no electromagnetic initial field and
uses a nonzero current curl. The second uses a divergence-free electric
field to hit a prescribed target at the fixed time π/4.
-/

theorem Launch.abs_flux {h : Even (n 0)} {c : Couplings} {b : Mode} {q v : ℝ}
    {z : ℝ → Duo n} (hz : Launch h c b q v z) (t : ℝ) (x : Sites n) :
    |flux (z t).1.2.1 2 0 x| = |signal (z t)| := by
  rw [hz.pattern]
  split <;> simp

theorem Launch.at_origin {h : Even (n 0)} {c : Couplings} {b : Mode} {q v : ℝ}
    {z : ℝ → Duo n} (hz : Launch h c b q v z) :
    currentR (duo c b q) (z 0).1 2 0 = -2 * q := by
  simp [hz.initial_current, parity_zero, occupied]

theorem Launch.electric_origin {h : Even (n 0)} {c : Couplings} {b : Mode} {q v : ℝ}
    {z : ℝ → Duo n} (hz : Launch h c b q v z) : (z 0).2.2 2 0 = -v := by
  simp [hz.electric, Cover.edge, parity_zero, sheet, pulse, occupied]

theorem Launch.onset {h : Even (n 0)} {c : Couplings} {b : Mode} {q v : ℝ}
    {z : ℝ → Duo n} (hz : Launch h c b q v z) :
    HasDerivAt (fun t => signal (z t)) v 0 ∧
    HasDerivAt (fun t => signalRate (z t)) (-2 * q) 0 := by
  refine ⟨(hz.velocity 0).congr_deriv hz.initial_rate, (hz.acceleration 0).congr_deriv ?_⟩
  rw [hz.initial_curl, hz.signal_zero, mul_zero, sub_zero]

structure Excitation (h : Even (n 0)) (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → Duo n) : Prop where
  launch : Launch h c b q 0 z
  electric_zero : (z 0).2.2 = 0
  nonzero_current : currentR (duo c b q) (z 0).1 2 0 ≠ 0
  nonzero_curl : curlJ c b q (z 0) ≠ 0
  limit : Tendsto (fun t => signal (z t) / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-q))
  signed : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < -q * signal (z t) ∧ signal (z t) ≠ 0
  simultaneous : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x, flux (z t).1.2.1 2 0 x ≠ 0
  immediate : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ signal (z t) ≠ 0

/-- Zero initial A and E, arbitrary mass and Wilson coefficient. The
strict signed limit concerns the actual unwrapped plaquette on n. -/
theorem current_only (h : Even (n 0)) (c : Couplings) (b : Mode) {q : ℝ}
    (hq : q ≠ 0) (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    Excitation h c b q (path h c q 0) := by
  have hz := launch h c b q 0 hy hv
  have ht : Tendsto (fun t => signal (path h c q 0 t) / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-q)) := by
    simp only [path, Function.comp_apply, signal_slab]
    apply excitation_limit (evolve_dynamics c.m c.r q (kick 0))
    simp [evolve_zero, kick, datum, pulse_zero]
  have hs := quadratic_punctured (neg_ne_zero.mpr hq) ht
  have hn : -2 * q ≠ 0 := mul_ne_zero (by norm_num) hq
  refine ⟨hz, ?_, hz.at_origin.trans_ne hn, hz.initial_curl.trans_ne hn,
    ht, hs, ?_, quadratic_immediate (neg_ne_zero.mpr hq) ht⟩
  · rw [hz.electric, neg_zero, pulse_zero, sheet_zero, Cover.edge_zero]
  · filter_upwards [hs] with t hs'
    intro x
    rw [hz.pattern]
    split
    · exact hs'.2
    · exact neg_ne_zero.mpr hs'.2

/-- A signed target B is met at the origin. Every parallel (2,0)-face
carries the same magnitude with the alternating orientation of the slab. -/
theorem prescribed (h : Even (n 0)) (c : Couplings) (b : Mode) (q B : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ∃ v, |v - 2*B| ≤ width c.r q ∧ Launch h c b q v (path h c q v) ∧
      signal (path h c q v (pi/4)) = B ∧
      ∀ x, |flux (path h c q v (pi/4)).1.2.1 2 0 x| = |B| := by
  obtain ⟨v, hbound, hB⟩ := hit_target c.m c.r q B
  have hz := launch h c b q v hy hv
  have he : signal (path h c q v (pi/4)) = B := by
    rw [path, Function.comp_apply, signal_slab]
    exact hB
  exact ⟨v, hbound, hz, he, fun x => (hz.abs_flux _ x).trans (congrArg abs he)⟩

/-- A common closed form exceeding any requested nonnegative threshold.
The sign of q does not affect the magnitude on any lifted face. -/
theorem above (h : Even (n 0)) (c : Couplings) (b : Mode) {q : ℝ} (L : ℝ)
    (hq : q ≠ 0) (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ∃ v, Launch h c b q v (path h c q v) ∧
      q * signal (path h c q v (pi/4)) = |L| + 1 ∧
      ∀ x, L < |q * flux (path h c q v (pi/4)).1.2.1 2 0 x| := by
  obtain ⟨v, _, hz, he, hall⟩ := prescribed h c b q ((|L| + 1) / q) hy hv
  have hqB : q * ((|L| + 1) / q) = |L| + 1 := by field_simp
  refine ⟨v, hz, by rw [he, hqB], fun x => ?_⟩
  rw [abs_mul, hall, ← abs_mul, hqB, abs_of_pos (by positivity : 0 < |L| + 1)]
  exact (le_abs_self L).trans_lt (lt_add_one _)


/-- The coordinator's gradient and energy obstructions apply to the
large array itself, so cancellation in a discrete divergence is excluded. -/
theorem full_turn (h : Even (n 0)) (c : Couplings) (b : Mode) {q : ℝ}
    (hq : q ≠ 0) (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    ∃ v, Launch h c b q v (path h c q v) ∧
      (∀ x, 2 * pi < |q * flux (path h c q v (pi/4)).1.2.1 2 0 x|) ∧
      Outside q (path h c q v (pi/4)).1.2.1 := by
  obtain ⟨v, hz, _, hall⟩ := above h c b (2*pi) hq hy hv
  exact ⟨v, hz, hall, above_full_turn (hall 0)⟩


/-- The estimate is valid for every full launch with these data, not
just for the velocity obtained from the intermediate value theorem. -/
theorem Launch.kick_bound {h : Even (n 0)} {c : Couplings} {b : Mode} {q v : ℝ}
    {z : ℝ → Duo n} (hz : Launch h c b q v z) (hy : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v^2 = 1) :
    |v - 2*signal (z (pi/4))| ≤ width c.r q := by
  have hh := (SeedCore.V5.PullGrid.launch h c b q v hy hv).pair.certified
  have he := hh.unique z hz.pair.certified.start hz.pair.certified.evolves
  rw [he, path, Function.comp_apply, signal_slab, abs_sub_comm]
  exact shooting_bound c.m c.r q v

/-- Under the quantitative shooting bound a sufficiently large target
forces a nonzero starting electric field. -/
theorem needs_electric {h : Even (n 0)} {c : Couplings} {b : Mode} {q v B : ℝ}
    {z : ℝ → Duo n} (hz : Launch h c b q v z)
    (hy : c.gY = 0) (hV : c.lam = 0 ∨ c.v^2 = 1) (hB : signal (z (pi/4)) = B)
    (hl : width c.r q < |2*B|) : (z 0).2.2 ≠ 0 := by
  have hb := hz.kick_bound hy hV
  rw [hB] at hb
  intro he
  have hv := hz.electric_origin
  rw [he] at hv
  have hv' : v = 0 := by simpa using hv.symm
  rw [hv', zero_sub, abs_neg] at hb
  exact hl.not_ge hb

/-- The two signals on one geometry and with the very same couplings. -/
theorem witnesses (h : Even (n 0)) (c : Couplings) (b : Mode) {q : ℝ}
    (B : ℝ) (hq : q ≠ 0) (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    Excitation h c b q (path h c q 0) ∧
      ∃ v, |v - 2*B| ≤ width c.r q ∧ Launch h c b q v (path h c q v) ∧
        signal (path h c q v (pi/4)) = B ∧
        ∀ x, |flux (path h c q v (pi/4)).1.2.1 2 0 x| = |B| :=
  ⟨current_only h c b hq hy hv, prescribed h c b q B hy hv⟩

/-- In particular, all 36 vertices are genuine lattice vertices, no link
is a self-loop, and the geometric shift has no square fixing a point. -/
theorem box_witnesses (c : Couplings) (b : Mode) {q : ℝ} (B : ℝ)
    (hq : q ≠ 0) (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    Separated box ∧ (∀ a (x : Sites box), after a (after a x) ≠ x) ∧
    Excitation box_even c b q (path box_even c q 0) ∧
    ∃ v, Launch box_even c b q v (path box_even c q v) ∧
      signal (path box_even c q v (pi/4)) = B := by
  obtain ⟨he, v, _, hz, hb, _⟩ := witnesses box_even c b B hq hy hv
  exact ⟨box_separated, box_not_two, he, v, hz, hb⟩

end SeedCore.V5.PullGrid
