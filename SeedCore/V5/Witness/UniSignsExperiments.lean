import SeedCore.V5.Witness.UniSignsImaging
import SeedCore.V5.Witness.UniSignsComparison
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

namespace SeedCore.V5.SignLock

open SeedCore.V5.Product SeedCore.V5.Product.Flavour SeedCore.V5.SpinU SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (axis currentAligned densityAligned scalarBalanced)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}

open SeedCore.V5.GaugeU SeedCore.V5.RadialU
open SeedCore.V5.B1Restrict (scalarBalanced_zero)

variable {u : SeedPair} (hu : normSq u = 1) {d : Model (Fin 2)}

open SeedCore.V5
open SeedCore.V5.B1Restrict (capEnergy capMagnetic halfBranch)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding pi join
open Topology
open Real (pi)

variable {h : Even (n 0)} {v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

/-- The measured physical history in the canonical variables of SeedCore.V5. -/
def archived (u : SeedPair) (q : ℝ) (w : ℝ → Duo n) :=
  axisPath u q (picked u ∘ w) (fun t => (w t).1.2.1) (fun t => (w t).2.2)

theorem archived_view (d : Model (Fin 2)) (q : ℝ) (z : ℝ → Duo n) :
    archived u q (view hu d ∘ z) = old u q z := by
  simp only [archived,old,Function.comp_def,picked_view,view_potential]
  rfl

structure CapAgreement (u : SeedPair) (q : ℝ) (c : Couplings) (w : ℝ → Duo n) : Prop where
  branch : ∀ t, halfBranch q (w t).1.2.1
  energy : ∀ t, capEnergy q (embed u q (w t).1.2.1) = emEnergy (w t).1.2.1 0
  force : ∀ t, capMagnetic q (w t).1.2.1 = magnetic (w t).1.2.1
  gauss : ∀ t x, G q (archived u q w t) x = 0
  motion : B1General.motion c (capEnergy q) q (archived u q w)
  unique : ∀ f : ℝ → Phase n, f 0 = archived u q w 0 → B1General.motion c (capEnergy q) q f →
    f = archived u q w

theorem cap_view (d : Model (Fin 2)) (he : Capped u q c z) :
    CapAgreement u q c (view hu d ∘ z) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,view_potential] using he.branch
  · simpa only [Function.comp_apply,view_potential] using he.energy
  · simpa only [Function.comp_apply,view_potential] using he.force
  · rw [archived_view]; exact he.gauss
  · rw [archived_view]; exact he.full
  · rw [archived_view]; exact he.unique

structure TurnOn (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → Duo n) : Prop where
  magnetic_zero : (z 0).1.2.1 = 0
  electric_zero : (z 0).2.2 = 0
  nonzero_current : currentR (duo c b q) (z 0).1 2 0 ≠ 0
  initial_curl : curlJ c b q (z 0) = -2 * q
  rate : Tendsto (fun t => signal (z t) / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-q))
  signed : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < -q * signal (z t) ∧ signal (z t) ≠ 0
  immediate : ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ signal (z t) ≠ 0

theorem turn_on (he : Excitation h c b q z) :
    TurnOn c b q (view hu (duo c b q) ∘ z) := by
  let e := duo c b q
  have hc : currentR e (view hu e (z 0)).1 = currentR e (z 0).1 :=
    GaugeU.currentR_invariant e (axisGauge (fun _ => hu)) 0 _
  refine ⟨?_,he.electric_zero,?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,view_potential] using he.launch.potential_zero
  · change currentR e (view hu e (z 0)).1 2 0 ≠ 0
    rw [hc]; exact he.nonzero_current
  · change SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux
      (currentR e (view hu e (z 0)).1) 2 0 0 = _
    rw [hc]; exact he.launch.initial_curl
  · simpa only [Function.comp_apply,view_signal] using he.limit
  · simpa only [Function.comp_apply,view_signal] using he.signed
  · simpa only [Function.comp_apply,view_signal] using he.immediate

theorem axis_initial_iff (h : Even (n 0)) (hm : c.m = 0) (hr : c.r = 0)
    (hy : c.gY = 0) (hv : vacuum c) (v : ℝ) (w : ℝ → Duo n) :
    Experiment hu h c b q v w ↔
      w 0 = view hu (duo c b q) (start h v) ∧ Motion (duo c b q) w := by
  constructor
  · intro e; exact ⟨e.certified.start,e.certified.evolves⟩
  · rintro ⟨hi,hz⟩
    let d := duo c b q
    let z := (view hu d).symm ∘ w
    have hh : view hu d ∘ z = w := funext fun _ => Equiv.apply_symm_apply _ _
    have hi' : z 0 = start h v := by
      exact (view hu d).injective ((congrFun hh 0).trans hi)
    have hz' : Motion d z :=
      (rotated_motion (fun _ => hu) d z).mp (show Motion d (view hu d ∘ z) from hh.symm ▸ hz)
    exact hh ▸ experiment hu hr hy hv ((initial_only h hm hr hy hv v z).mpr ⟨hi',hz'⟩)

end SeedCore.V5.SignLock
