import SeedCore.V5.Sector.UniSignsPhysical
import SeedCore.V5.Witness.UniSignsGrid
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

/-- The measured fields are computed from the actual two charged fields
by the archived Hopf projection, independently of any solution. -/
def channel (u : SeedPair) (i : Fin 2) (s : Duo n) : DiracField n :=
  fun x => (unmix u (s.1.2.2 i x)).1

def picked (u : SeedPair) (s : Duo n) : DoubletField n :=
  join u (channel u 0 s) (channel u 1 s)

theorem read_rotated (d : Model (Fin 2)) (i : Fin 2) (s : Duo n) (x : Sites n) :
    channel u i (view hu d s) x = s.1.2.2 i x 0 := by
  unfold channel view
  rw [rotated_spin]
  simp only [unmix,← actSpinor_mul,(frame_su2 hu).1,actSpinor_one]

theorem picked_view (d : Model (Fin 2)) (s : Duo n) :
    picked u (view hu d s) = take u s := by
  simp only [picked,show channel u 0 (view hu d s) = readP s from funext (read_rotated hu d 0 s),
    show channel u 1 (view hu d s) = readD s from funext (read_rotated hu d 1 s),take]

theorem view_potential (d : Model (Fin 2)) (s : Duo n) :
    (view hu d s).1.2.1 = s.1.2.1 := by
  change gaugeLinks 0 s.1.2.1 = _
  funext a x
  simp [gaugeLinks]

theorem view_signal (d : Model (Fin 2)) (s : Duo n) :
    signal (view hu d s) = signal s := by
  rw [signal,view_potential,signal]

theorem view_bosons (d : Model (Fin 2)) (s : Duo n) (hU : s.1.1.1 = fun _ _ => 1)
    (hE : s.2.1 = 0) (hφ : s.1.1.2 = fun _ => fromSeed pole) :
    let w := view hu d s
    w.1.1.1 = (fun _ _ => 1) ∧ w.2.1 = 0 ∧ w.1.1.2 = (fun _ => fromSeed u) := by
  have he : s.2.1.1 = 0 := congrArg Prod.fst hE
  have hp : s.2.1.2 = 0 := congrArg Prod.snd hE
  obtain ⟨hl,hh,he',hp',_,_⟩ :=
    rotated_bosons d (fun _ => hu) s 1 0 hU (by rw [hφ]; funext x; exact (one_smul ℝ _).symm)
      he (by rw [hp]; funext x; exact (zero_smul _ _).symm)
  exact ⟨hl.trans (constant_links hu),Prod.ext he' (hp'.trans (funext fun _ => zero_smul _ _)),
    hh.trans (funext fun _ => one_smul ℝ _)⟩

end SeedCore.V5.SignLock
