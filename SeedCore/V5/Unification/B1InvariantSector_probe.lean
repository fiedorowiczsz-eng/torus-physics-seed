import SeedCore.V5.Sector.UniLockedCritical
import SeedCore.V5.Sector.UniPairWaves
import SeedCore.V5.Sector.UniSignsPhysical
import SeedCore.V5.Sector.UniResponses
import SeedCore.V5.Sector.JetExact
import SeedCore.V5.Sector.JetOriginTransfer
import SeedCore.V5.Sector.UniHiggsBandsResult
import SeedCore.V5.Sector.UniRadialFlow
import SeedCore.V5.Sector.AxisFConstraint
import SeedCore.V5.Sector.AxisFFrames
import SeedCore.V5.Sector.AxisFSmall
import SeedCore.V5.Sector.AxisFSymplectic
import SeedCore.V5.Sector.AxisFTransverse
import SeedCore.V5.Sector.AxisFWide
import SeedCore.V5.Sector.AxisFZero
import SeedCore.V5.Sector.CPTestActive
import SeedCore.V5.Sector.CPTestExcitation
import SeedCore.V5.Sector.CPTestFrozen
import SeedCore.V5.Sector.CPTestJoint
import SeedCore.V5.Sector.CPTestNoExtension
import SeedCore.V5.Sector.CPTestScalar
import SeedCore.V5.Sector.CPTestSharp
import SeedCore.V5.Sector.CPTestSigns
import SeedCore.V5.Sector.CPTestTilt
import SeedCore.V5.Sector.CPTestVariation
import SeedCore.V5.Sector.CPTestYukawa
import SeedCore.V5.Sector.RadialUStanding
import SeedCore.V5.Sector.SpinUFeedback
import SeedCore.V5.Sector.SpinUInterference
import SeedCore.V5.Sector.SpinUNeutral
import SeedCore.V5.Sector.SpinUSharp
import SeedCore.V5.Sector.SpinUSupport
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

namespace SeedCore.V5

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

open SeedCore.V5.SignLock SeedCore.V5.PullGrid SeedCore.V5.LockU
open SeedCore.V5.Polynomial (Passes PassesPair Measured)
open SeedCore.V5.Response.Bands (AllTestsFreeze)

/-- The two-flavour involution, its physical fixed points, the unrestricted
four-flavour reduction and finite tests in the radial sector. No alignment
or cancellation of a source along an orbit is a premise. -/
structure SectorResults (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop where
  involution : ∀ u (hu : normSq u = 1) d, Function.Involutive (atAxis (n := n) hu d)
  energy : ∀ u (hu : normSq u = 1) (d : Model (Fin 2)),
    d.c.m = 0 → d.c.r = 0 → d.c.gY = 0 → ∀ s : Duo n,
      Product.energy d (atAxis hu d s) = Product.energy d s
  flow : ∀ u (hu : normSq u = 1) (d : Model (Fin 2)),
    d.c.m = 0 → d.c.r = 0 → d.c.gY = 0 → ∀ z : ℝ → Duo n, Motion d z →
      Motion d (atAxis hu d ∘ z)
  sector : ∀ u (hu : normSq u = 1) (d : Model (Fin 2)),
    d.c.m = 0 → d.c.r = 0 → d.c.gY = 0 → vacuum d.c → ∀ s : Duo n,
    valid s → atAxis hu d s = s → s.1.1.2 = (fun _ => fromSeed u) → s.2.1.2 = 0 →
    ∃! z, Certified d s 0 z ∧ ∀ t, atAxis hu d (z t) = z t ∧
      PhysicalSlice u d (z t) ∧ (z t).1.1.2 = (fun _ => fromSeed u) ∧ (z t).2.1.2 = 0
  readout : ∀ (c : Couplings) b q, c.m = 0 → c.r = 0 → c.gY = 0 → vacuum c →
    ∀ z : ℝ → Duo n, Motion (duo c b q) z → mirror (z 0) = z 0 → ∀ t, InSlice c b q (z t)
  radial : ∀ c b q (s : RadialState n) a, ∃! r, r a = s ∧ Solves c b q r
  restriction : ∀ c b q (s : RadialState n) a (z : ℝ → World n Four),
    Motion (quartet c b q) z → z a = toWorld s →
    toWorld ∘ observe ∘ z = z ∧ Solves c b q (observe ∘ z) ∧ (observe ∘ z) a = s
  higgs : ∀ c b q, ∃ N : ℕ, ∀ (s : RadialState n) a (z : ℝ → World n Four),
    Motion (quartet c b q) z → z a = toWorld s →
    ((∀ t, (z t).1.1.2 = radialField s.2.2.1 ∧ (z t).2.1.2 = 0) ↔ Passes c b q N s)
  measured : ∀ c b q, ∃ N : ℕ, ∀ (s : RadialState n) a (z : ℝ → World n Four),
    Motion (quartet c b q) z → z a = toWorld s →
    ∀ u, normSq u = 1 → ((∀ t, Measured c b q u (observe (z t))) ↔ PassesPair c b q N s)
  yukawa : ∀ (c : Couplings) b q, vacuum c → q ≠ 0 → ∀ u, normSq u = 1 →
    (AllTestsFreeze c b q u ↔ c.gY = 0)
  quartet_form : ∀ k (d : Model Four) (s : World n Four) X Y,
    form d (symmetry k s) (QuartetForm.turn k X) (QuartetForm.turn k Y) = form d s X Y
  variations : ∀ c b q (z : ℝ → World n Four) a, valid (z a) → Fixed (z a) →
    (Motion (quartet c b q) z ↔ QuartetForm.RestrictedPath (quartet c b q) z)
  balanced_pulse : ∀ (h : Even (n 0)) (c : Couplings) b q, c.m = 0 → c.r = 0 → vacuum c →
    ∀ F W, ∃! r, Counterflow.BalancedWave c b q h F W r
  responses : ∀ (c : Couplings) b q, c.m = 0 → c.r = 0 → 0 < c.lam → c.v^2 = 1 →
    c.gY ≠ 0 → q ≠ 0 → Response.YukawaResponses c b q

theorem invariant_sector : SectorResults n := by
  refine ⟨fun _ hu => involution_at hu,fun _ hu _ => energy_at hu,
    fun _ hu _ hm hr hy _ => motion_at hu hm hr hy,fun _ hu _ => physical_axis hu,
    fun _ _ _ hm hr hy hv _ => slice hm hr hy hv,radial_global,
    fun _ _ _ _ _ _ hm hi => ⟨locked_forever hm hi,locked_solution hm hi⟩,
    Polynomial.finite_higgs_test,?_,fun _ b _ hv hq _ hu =>
      Response.Bands.all_tests_freeze_iff hv b hq hu, QuartetForm.symplectic,
      QuartetForm.initial_variational_iff,Counterflow.balanced_wave,Response.same_couplings⟩
  intro c b q
  obtain ⟨N,_,h⟩ := Polynomial.finite_pair_test (n := n) c b q
  exact ⟨N,fun s a z hm hi u hu => (h s a z hm hi u hu).1⟩

end SeedCore.V5
