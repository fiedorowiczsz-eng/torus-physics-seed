import SeedCore.V5.Sector.UniSignsFull
import SeedCore.V5.Sector.UniRotMaxwell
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

/-- A change of physical colour coordinates, acting on the two full
doublets as well as on both colour momenta and on the links. -/
def view (d : Model (Fin 2)) : Duo n ≃ Duo n :=
  rotate d (fun _ => hu)

def atAxis (d : Model (Fin 2)) (s : Duo n) : Duo n :=
  view hu d (mirror ((view hu d).symm s))

theorem atAxis_view (d : Model (Fin 2)) (s : Duo n) :
    atAxis hu d (view hu d s) = view hu d (mirror s) := by
  rw [atAxis,Equiv.symm_apply_apply]

theorem involution_at (d : Model (Fin 2)) : Function.Involutive (atAxis (n := n) hu d) := by
  intro w
  obtain ⟨s,rfl⟩ := (view hu d).surjective w
  rw [atAxis_view,atAxis_view,twice s]

theorem energy_at (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (s : Duo n) : energy d (atAxis hu d s) = energy d s := by
  obtain ⟨p,rfl⟩ := (view hu d).surjective s
  rw [atAxis_view,view,rotate_energy,rotate_energy,invariant_energy hm hr hy]

theorem motion_at (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    {z : ℝ → Duo n} (hz : Motion d z) : Motion d (atAxis hu d ∘ z) :=
  conjugate_property (Motion d) (view hu d) mirror
    (rotated_motion (fun _ => hu) d) (fun _ ht => equivariance hm hr hy ht) z hz

theorem initial_at (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    {z : ℝ → Duo n} (hz : Motion d z) (t₀ : ℝ) :
    atAxis hu d (z t₀) = z t₀ ↔ ∀ t, atAxis hu d (z t) = z t :=
  initial_fixed hz (fun _ h => motion_at hu hm hr hy h) t₀

theorem frame_fields (d : Model (Fin 2)) (s : Duo n) :
    let w := view hu d s
    (w.1.1.2 = (fun _ => fromSeed u) ∧ w.2.1.2 = 0) ↔
      (s.1.1.2 = (fun _ => fromSeed pole) ∧ s.2.1.2 = 0) := by
  let L := adjMap (adjoint_unitary (frame_su2 hu))
  have hi : Function.Injective L := by
    exact Function.LeftInverse.injective
      (f := L) (g := adj (isUnitaryMat_conjTranspose (adjoint_unitary (frame_su2 hu))))
      (adj_inverse (adjoint_unitary (frame_su2 hu)))
  have hp : L (fromSeed pole) = fromSeed u := by
    change adj (adjoint_unitary (frame_su2 hu)) (fromSeed pole) = _
    simpa only [one_smul] using adj_pole hu 1
  change ((fun x => L (s.1.1.2 x)) = (fun _ => fromSeed u) ∧
    (fun x => L (s.2.1.2 x)) = 0) ↔ _
  have hz (x : Color) : L x = 0 ↔ x = 0 :=
    (show L x = 0 ↔ L x = L 0 by rw [map_zero]).trans hi.eq_iff
  rw [← hp]
  simp only [funext_iff,hi.eq_iff,hz,Pi.zero_apply]

theorem frame_freeze (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    {z : ℝ → Duo n} (hz : Motion d z) (hv : valid (z 0)) (hi : atAxis hu d (z 0) = z 0)
    (hφ : (z 0).1.1.2 = fun _ => fromSeed u) (hπ : (z 0).2.1.2 = 0) :
    (∀ t, (z t).1.1.2 = (fun _ => fromSeed u) ∧ (z t).2.1.2 = 0) ↔ vacuum d.c := by
  let w := (view hu d).symm ∘ z
  have he (t : ℝ) : view hu d (w t) = z t := Equiv.apply_symm_apply _ _
  have hw : Motion d w := (rotated_motion (fun _ => hu) d w).mp
    (show Motion d (view hu d ∘ w) from (show view hu d ∘ w = z from funext he).symm ▸ hz)
  have hwv : valid (w 0) := (GaugeU.valid_iff d (axisGauge (fun _ => hu)) 0 _).mp
    (show valid (view hu d (w 0)) from (he 0).symm ▸ hv)
  have hwi : mirror (w 0) = w 0 := (view hu d).injective (hi.trans (he 0).symm)
  have hs (t : ℝ) := frame_fields hu d (w t)
  simp only [he] at hs
  obtain ⟨h₁,h₂⟩ := (hs 0).mp ⟨hφ,hπ⟩
  exact (forall_congr' hs).trans (radius_criterion hm hr hy hw hwv hwi h₁ h₂)

end SeedCore.V5.SignLock
