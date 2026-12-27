import SeedCore.V5.Sector.LockUPropagation
import SeedCore.V5.Sector.LockUGauss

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
open SeedCore.V5.Product
namespace SeedCore.V5.LockU

/-! Entry points for the unrestricted colour–flavour argument.
Neither validity nor alignment is imposed on the ambient vector field.
The only Cauchy hypothesis below concerns uniqueness among all solutions. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem full_symmetries (c : Couplings) (b : Mode) (q : ℝ) (k : Mirror) :
    Function.Involutive (symmetry (n := n) k) ∧
    (∀ s : World n Four, valid (symmetry k s) ↔ valid s) ∧
    (∀ s : World n Four, energy (quartet c b q) (symmetry k s) = energy (quartet c b q) s) ∧
    (∀ s : World n Four, particles (quartet c b q) (symmetry k s) = particles (quartet c b q) s) ∧
    (∀ s : World n Four, Law (quartet c b q) (symmetry k s) ↔ Law (quartet c b q) s) ∧
    (∀ s : World n Four, speed (quartet c b q) (symmetry k s) =
      symmetry k (speed (quartet c b q) s)) ∧
    (∀ z : ℝ → World n Four, Motion (quartet c b q) (fun t => symmetry k (z t)) ↔
      Motion (quartet c b q) z) :=
  ⟨symmetry_involutive k, valid_symmetry_iff k, energy_invariant k c b q,
    particles_symmetry k c b q, law_iff k c b q, speed_transform k c b q, motion_iff k c b q⟩

/-- All conclusions follow from the initial lock and uniqueness.
The real Gauss law remains a separate initial constraint. -/
theorem initial_data_lock {c : Couplings} {b : Mode} {q : ℝ}
    {z : ℝ → World n Four} {t₀ : ℝ} {P D : DiracField n} {A E : LinkArray n}
    {φ πh : Sites n → ℝ} (hz : Motion (quartet c b q) z)
    (hi : z t₀ = lock P D A E φ πh)
    (hu : ∀ y : ℝ → World n Four, y t₀ = z t₀ → Motion (quartet c b q) y → y = z)
    (t : ℝ) :
    Fixed (z t) ∧
    z t = lock (readP (z t).1.2.2) (readD (z t).1.2.2) (z t).1.2.1 (z t).2.2
      (amplitude (z t).1.1.2) (amplitude (z t).2.1.2) ∧
    (∀ x, gaussSU (quartet c b q) (z t) x = 0) ∧
    (∀ i, SeedCore.V5.B1Restrict.densityAligned pole ((z t).1.2.2 i) ∧
      SeedCore.V5.B1Restrict.currentAligned pole c.r
        (linksAt (quartet c b q) (z t).1 i) ((z t).1.2.2 i)) ∧
    (∀ a x (K : Color), (∑ i, jrCurrent K.val c.r (linksAt (quartet c b q) (z t).1 i)
      ((z t).1.2.2 i) a x) = 0) := by
  have hf : Fixed (z t₀) := by rw [hi]; exact lock_fixed P D A E φ πh
  have ht := fixed_propagates hz hu hf t
  exact ⟨ht, lock_propagates hz hu hi t, ht.gaussSU_zero c b q,
    fun i => ⟨ht.densityAligned i, ht.currentAligned c b q i⟩, ht.total_current_zero c b q⟩

end SeedCore.V5.LockU
