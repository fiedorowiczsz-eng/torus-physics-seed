import SeedCore.V5.Sector.SpinUMotion
import SeedCore.V5.Unification.UniHamilton

/-!
# Zachowanie pełnej formy symplektycznej

W lewym trywializowaniu przekształcenie obejmuje także składnik
z nawiasem dwóch kierunków łączy. Waga materii nie ulega zmianie.
-/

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
namespace SeedCore.V5.SpinU

variable {ι : Type} {n : Fin 3 → ℕ}

/-- Działanie na zmiennych stycznych w lewym trywializowaniu. -/
def sigmaDir (v : Dir n ι) : Dir n ι :=
  ((reflMom v.1.1, reflMom v.1.2), v.2.1, fun i => reflSpin (v.2.2 i))

theorem sigmaDir_sq (v : Dir n ι) : sigmaDir (sigmaDir v) = v := by
  simp only [sigmaDir, reflMom_sq, reflSpin_sq]

variable [Fintype ι]

theorem sigma_tangent (s : World n ι) (v : Dir n ι) :
    embedDir (sigma s) (sigmaDir v) = sigma (embedDir s v) := by
  exact Prod.ext (Prod.ext (Prod.ext
    (funext fun a => funext fun x => reflect_speed (s.1.1.1 a x) (v.1.1.1 a x)) rfl) rfl) rfl

/-- Forma jest zachowana dla wszystkich parametrów. Przy niezerowej masie
przeszkoda leży w energii, a nie w geometrii symplektycznej. -/
theorem sigma_form (d : Model ι) (s : World n ι) (u v : Dir n ι) :
    form d (sigma s) (sigmaDir u) (sigmaDir v) = form d s u v := by
  simp only [form, sigma_apply, sigmaDir, reflMom_bracket, reflMom_metric, reflSpin_area]

variable [∀ a, NeZero (n a)] {d : Model ι}

theorem sigma_generator (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    {s : World n ι} (hs : valid s) :
    generator d (sigma s) = sigmaDir (generator d s) := by
  apply embedDir_injective (sigma_valid hs)
  rw [realized, sigma_tangent, realized, sigma_speed hm hr hy]

theorem sigma_canonical_iff (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    {s : World n ι} (hs : valid s) (v : Dir n ι) :
    Canonical d (sigma s) (sigmaDir v) ↔ Canonical d s v := by
  rw [canonical_iff d (sigma_valid hs), canonical_iff d hs, sigma_generator hm hr hy hs]
  exact ⟨fun h => Function.Involutive.injective sigmaDir_sq h, congrArg sigmaDir⟩

theorem sigma_hamilton_path_iff (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (z : ℝ → World n ι) :
    HamiltonPath d (fun t => sigma (z t)) ↔ HamiltonPath d z := by
  rw [canonical_path, canonical_path, sigma_motion_iff hm hr hy]
  simp only [sigma_valid_iff]

/-- Jedna sygnatura dla symetrii całego układu hamiltonowskiego. -/
theorem hamiltonian_involution (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0) :
    Function.Involutive (sigma (n := n) (ι := ι)) ∧
    (∀ (s : World n ι) (u v : Dir n ι),
      form d (sigma s) (sigmaDir u) (sigmaDir v) = form d s u v) ∧
    (∀ s : World n ι, energy d (sigma s) = energy d s) ∧
    (∀ s : World n ι, speed d (sigma s) = sigma (speed d s)) ∧
    (∀ z : ℝ → World n ι, Motion d (fun t => sigma (z t)) ↔ Motion d z) :=
  ⟨involution, sigma_form d, sigma_energy hm hr hy, sigma_speed hm hr hy,
    fun _ => sigma_motion_iff hm hr hy⟩

end SeedCore.V5.SpinU
