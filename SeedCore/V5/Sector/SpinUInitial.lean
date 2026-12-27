import SeedCore.V5.Sector.SpinUAligned
import SeedCore.V5.Sector.SpinURadial

/-!
# Niezmienniczość sektora wyłącznie z danych początkowych

Kolejność argumentów jest istotna. Jednoznaczność pełnych równań
wymusza osiowość. Dopiero potem stosujemy jednoznaczność fali skalarnej.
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} {d : Model ι}

theorem Sector.no_drive {s : World n ι} (h : Sector s) (d : Model ι) :
    radialDrive d s = 0 := by
  funext x
  have he (i : ι) := (h.spin i x).radial_source d.mode (d.y i)
  simp [radialDrive, he]

variable [∀ a, NeZero (n a)] {z : ℝ → World n ι}

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem pole_rest_iff (s : World n ι) :
    Rest s 1 ↔ s.1.1.2 = (fun _ => fromSeed pole) ∧ s.2.1.2 = 0 := by
  simp [Rest]

/-- Kryterium w sektorze obejmuje także hipotetyczne trajektorie
z niezerowym gY, jeśli przez cały czas spełniają podział chiralny. -/
theorem sector_rest_iff {r : ℝ} (hz : HiggsPath d z) (hv : valid (z 0))
    (hs : ∀ t, Sector (z t)) (h0 : Rest (z 0) r) :
    (∀ t, Rest (z t) r) ↔ restoring d.c r = 0 := by
  rw [rest_iff_drive hz hv (fun t => (hs t).axial) h0]
  constructor
  · intro h
    have hh := h 0 0
    rw [(hs 0).no_drive, Pi.zero_apply] at hh
    exact hh.symm
  · intro h t x
    rw [(hs t).no_drive, Pi.zero_apply, h]

/-- Twierdzenie dwustronne tylko z danych w zerze, pełnych równań
i jednoznaczności wśród wszystkich trajektorii. -/
theorem initial_higgs_iff (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (hz : Motion d z)
    (hv : valid (z 0)) (hs : Sector (z 0))
    (hφ : (z 0).1.1.2 = fun _ => fromSeed pole) (hπ : (z 0).2.1.2 = 0) :
    (∀ t, (z t).1.1.2 = (fun _ => fromSeed pole) ∧ (z t).2.1.2 = 0) ↔
      d.c.lam = 0 ∨ d.c.v ^ 2 = 1 := by
  have h := sector_rest_iff (higgs_motion hz) hv
    (fun t => (aligned_by_initial hm hr hy hz hs t).1)
    ((pole_rest_iff _).mpr ⟨hφ,hπ⟩)
  simpa only [pole_rest_iff, restoring_one_iff] using h

/-- Łączny wniosek w każdej chwili, bez założenia osiowości trajektorii.
Zerowy pęd dotyczy całego pola w algebrze. -/
theorem initial_sector (hm : d.c.m = 0) (hr : d.c.r = 0) (hy : d.c.gY = 0)
    (he : d.c.lam = 0 ∨ d.c.v ^ 2 = 1)
    (hz : Motion d z)
    (hv : valid (z 0)) (hs : Sector (z 0))
    (hφ : (z 0).1.1.2 = fun _ => fromSeed pole) (hπ : (z 0).2.1.2 = 0) (t : ℝ) :
    valid (z t) ∧ sigma (z t) = z t ∧ Sector (z t) ∧ Aligned d (z t) ∧
    (∀ i, SeedCore.V5.B1Restrict.scalarBalanced pole d.c.lam d.c.v (d.y i) ((z t).1.2.2 i)) ∧
    (z t).1.1.2 = (fun _ => fromSeed pole) ∧ (z t).2.1.2 = 0 := by
  obtain ⟨hf,ha⟩ := aligned_by_initial hm hr hy hz hs t
  exact ⟨valid_from_higgs (higgs_motion hz) hv t,
    (fixed_iff _).mpr hf,hf,ha,fun i => scalar_balanced hy he _ i,
    (initial_higgs_iff hm hr hy hz hv hs hφ hπ).mpr he t⟩

end SeedCore.V5.SpinU
