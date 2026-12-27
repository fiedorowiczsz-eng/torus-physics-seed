import SeedCore.V5.Witness.PullGridSlab
import SeedCore.V5.Witness.PullGridPeriod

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

/-!
The physical lattice can have arbitrarily long sides. In this sector the
*solution* has primitive period two in direction 0, and period one in the
two remaining directions. Uniqueness prevents a shorter period at any time.
-/

def start (h : Even (n 0)) (v : ℝ) : Duo n := (parity h).slab (kick v)

def path (h : Even (n 0)) (c : Couplings) (q v : ℝ) : ℝ → Duo n :=
  (parity h).slab ∘ evolve c.m c.r q (kick v)

theorem density_start (h : Even (n 0)) (v : ℝ) (x : Sites n) :
    diracDensity (readP (start h v) x) = occupied ((parity h).site x) := by
  rw [start, Cover.readP_slab]
  by_cases hx : (parity h).site x = 0 <;>
    simp [Cover.node, kick, Slab.up, plus, seedMatter, occupied, hx, diracDensity, normSq]

theorem period_start (h : Even (n 0)) (v : ℝ) (a : Fin 3) (j : ℕ) :
    (shift a j).world (start h v) = start h v ↔ twoSites a ∣ j := by
  constructor
  · intro he
    have hd := congrArg (fun s : Duo n => diracDensity (readP s 0)) he
    change diracDensity (readP (start h v) (advance a j 0)) =
      diracDensity (readP (start h v) 0) at hd
    rw [density_start, density_start, Cover.advance_site, parity_zero] at hd
    by_contra hn
    have ha := mt (advance_return a j (0 : Site)).mp hn
    simp [occupied, ha] at hd
  · exact (parity h).periodic (atRest (kick v)) a j

theorem period_motion (h : Even (n 0)) (v : ℝ) {d : Model (Fin 2)} {z : ℝ → Duo n}
    (hm : Motion d z) (hi : z 0 = start h v) (t : ℝ) (a : Fin 3) (j : ℕ) :
    (shift a j).world (z t) = z t ↔ twoSites a ∣ j := by
  have hs := ((shift a j).motion_iff d z).mpr hm
  rw [← period_start h v, ← hi]
  exact ⟨fun he => congrFun (hs.equality hm (t₀ := t) he) 0,
    fun he => congrFun (hs.equality hm (t₀ := 0) he) t⟩

theorem signal_slab (h : Even (n 0)) (w : Variables) :
    signal ((parity h).slab w) = Slab.induction w := by
  change flux ((parity h).edge (sheet w.2.1)) 2 0 0 = _
  rw [Cover.flux_site, parity_zero]
  rfl

theorem signalRate_slab (h : Even (n 0)) (w : Variables) :
    signalRate ((parity h).slab w) = Slab.rate w := by
  change -flux ((parity h).edge (sheet w.2.2)) 2 0 0 = _
  rw [Cover.flux_site, parity_zero, sheet_flux, Slab.rate]
  ring

theorem curlJ_slab (h : Even (n 0)) (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) :
    curlJ c b q ((parity h).slab w) = drive c.r q w := by
  change flux (currentR (duo c b q) ((parity h).config (atRest w).1)) 2 0 0 = _
  rw [Cover.currentR_edge, Cover.flux_site, parity_zero, drive_flux]

theorem layer_cases (x : Site) : x = 0 ∨ x = after 0 0 := by
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (x 0) with h|h
  · exact Or.inl ((layer_iff x).mp h)
  · right
    funext a
    fin_cases a
    · simpa [after] using h
    · exact Subsingleton.elim (α := Fin 1) _ _
    · exact Subsingleton.elim (α := Fin 1) _ _

theorem pattern_slab (h : Even (n 0)) (w : Variables) (x : Sites n) :
    flux ((parity h).slab w).1.2.1 2 0 x =
      if (parity h).site x = 0 then signal ((parity h).slab w)
      else -signal ((parity h).slab w) := by
  rw [signal_slab]
  change flux ((parity h).edge (sheet w.2.1)) 2 0 x = _
  rw [Cover.flux_site]
  rcases layer_cases ((parity h).site x) with hx|hx
  · simp [hx, Slab.induction]
  · simp [hx, shifted_ne, Slab.induction, sheet_flux, twoSites_twice]

theorem current_start (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    (a : Fin 3) (x : Sites n) :
    currentR (duo c b q) (start h v).1 a x =
      if a = 2 then -2 * q * occupied ((parity h).site x) else 0 := by
  change currentR _ ((parity h).config (atRest (kick v)).1) a x = _
  rw [Cover.currentR_site, net_current, full_source]
  have hc := charge_layers c.r q ((parity h).site x)
  rw [pulse_zero] at hc
  simp only [kick, sheet, hc]

/-- Initial data family used for both signals. All quantities refer to
the large lattice, including both time derivatives of its real flux. -/
structure Launch (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ) (z : ℝ → Duo n) : Prop where
  pair : ExactPair c b q (parity h).degree (start h v) z
  potential_zero : (z 0).1.2.1 = 0
  electric : (z 0).2.2 = (parity h).edge (sheet (pulse (-v)))
  signal_zero : signal (z 0) = 0
  initial_rate : signalRate (z 0) = v
  initial_curl : curlJ c b q (z 0) = -2 * q
  initial_current : ∀ a x, currentR (duo c b q) (z 0).1 a x =
    if a = 2 then -2 * q * occupied ((parity h).site x) else 0
  velocity : ∀ t, HasDerivAt (fun u => signal (z u)) (signalRate (z t)) t
  acceleration : ∀ t, HasDerivAt (fun u => signalRate (z u))
    (curlJ c b q (z t) - 4 * signal (z t)) t
  periodic : ∀ t a j, (shift a j).world (z t) = z t ↔ twoSites a ∣ j
  pattern : ∀ t x, flux (z t).1.2.1 2 0 x =
    if (parity h).site x = 0 then signal (z t) else -signal (z t)

theorem launch (h : Even (n 0)) (c : Couplings) (b : Mode) (q v : ℝ)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v^2 = 1) :
    Launch h c b q v (path h c q v) := by
  have hw := evolve_dynamics c.m c.r q (kick v)
  have hn : (∑ y, diracDensity (Slab.up (evolve c.m c.r q (kick v) 0).1 y)) = 1 := by
    rw [evolve_zero]
    exact initial_pop
  have he := (parity h).exact_slab c b q hy hv hw hn
  rw [evolve_zero] at he
  have hi : path h c q v 0 = start h v := he.certified.start
  refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    period_motion h v he.certified.evolves hi, fun _ => pattern_slab h _⟩
  · rw [hi]
    change (parity h).edge (sheet 0) = 0
    rw [sheet_zero, Cover.edge_zero]
  · rw [hi]
    rfl
  · rw [hi, start, signal_slab, (launch_velocity v).1]
  · rw [hi, start, signalRate_slab, (launch_velocity v).2]
  · rw [hi, start, curlJ_slab, launch_charge]
  · rw [hi]
    exact current_start h c b q v
  · intro t
    simp only [path, Function.comp_apply, signal_slab, signalRate_slab]
    exact flux_velocity hw t
  · intro t
    simp only [path, Function.comp_apply, signal_slab, signalRate_slab, curlJ_slab]
    exact field_equation hw t

end SeedCore.V5.PullGrid
