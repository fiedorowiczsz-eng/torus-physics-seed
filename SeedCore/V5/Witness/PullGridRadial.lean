import SeedCore.V5.Witness.PullGridMotion
import SeedCore.V5.Witness.PullGridV4
import SeedCore.V5.Sector.RadialU
import SeedCore.V5.Sector.OnsetSystem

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

open SeedCore.V5.RadialU SeedCore.V5.Onset

namespace Cover

variable {n l : Fin 3 → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (l a)]
variable (p : Cover n l)

/-!
Four independent fundamentals in the locked sector. The comparison uses
both orientations of the Yukawa coupling and the full scalar equation.
-/

theorem lock_world (P D : DiracField l) (A E : LinkArray l) (φ πh : Sites l → ℝ) :
    p.world (lock P D A E φ πh) =
      lock (p.node P) (p.node D) (p.edge A) (p.edge E) (p.node φ) (p.node πh) := rfl

theorem lap_site (φ : Sites l → ℝ) (x : Sites n) :
    lap (p.node φ) x = lap φ (p.site x) := by
  simp only [lap, node, p.forward, p.backward]

theorem kg_site (c : Couplings) (b : Mode) (P D : DiracField l) (φ : Sites l → ℝ)
    (x : Sites n) :
    kg c b (p.node P) (p.node D) (p.node φ) x = kg c b P D φ (p.site x) := by
  rw [kg, kg, p.lap_site]
  rfl

theorem radialDW_site (b : Mode) (m r y e : ℝ) (A : LinkArray l) (φ : Sites l → ℝ)
    (P : DiracField l) (x : Sites n) :
    radialDW b m r y e (p.edge A) (p.node φ) (p.node P) x =
      radialDW b m r y e A φ P (p.site x) := by
  rw [radialDW, radialDW, p.diracWilsonH_site]
  rfl

theorem radial_iff (c : Couplings) (b : Mode) (q : ℝ)
    (P D : ℝ → DiracField l) (A E : ℝ → LinkArray l) (φ πh : ℝ → Sites l → ℝ) :
    RadialSystem c b q (p.node ∘ P) (p.node ∘ D) (p.edge ∘ A) (p.edge ∘ E)
      (p.node ∘ φ) (p.node ∘ πh) ↔ RadialSystem c b q P D A E φ πh := by
  rw [← local_lock_iff, ← local_lock_iff]
  exact p.local_iff (quartet c b q) (fun t => lock (P t) (D t) (A t) (E t) (φ t) (πh t))

def radial (s : RadialState l) : RadialState n :=
  ((p.node s.1.1, p.node s.1.2), (p.edge s.2.1.1, p.edge s.2.1.2),
    p.node s.2.2.1, p.node s.2.2.2)

theorem toWorld_radial (s : RadialState l) : toWorld (p.radial s) = p.world (toWorld s) := rfl

theorem solves_iff (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → RadialState l) :
    Solves c b q (p.radial ∘ z) ↔ Solves c b q z := by
  rw [Onset.solves_iff, Onset.solves_iff]
  exact p.radial_iff c b q (fun t => (z t).1.1) (fun t => (z t).1.2)
    (fun t => (z t).2.1.1) (fun t => (z t).2.1.2)
    (fun t => (z t).2.2.1) (fun t => (z t).2.2.2)

theorem certify_radial {c : Couplings} {b : Mode} {q : ℝ}
    {z : ℝ → RadialState l} (hz : Solves c b q z) (t₀ : ℝ) :
    Certified (quartet c b q) (toWorld (p.radial (z t₀))) t₀ (toWorld ∘ p.radial ∘ z) := by
  have hh := (Onset.solves_iff _ _ _ _).mp ((p.solves_iff _ _ _ _).mpr hz)
  have hl := (local_lock_iff _ _ _ _ _ _ _ _ _).mpr hh
  refine certify rfl ((local_equations _ _).mp hl) ?_
  intro t a x
  simp [toWorld, lock, IsSU2Mat]

end Cover

end SeedCore.V5.PullGrid
