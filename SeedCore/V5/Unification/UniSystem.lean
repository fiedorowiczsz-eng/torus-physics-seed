import SeedCore.V5.Unification.UniMoving
import SeedCore.V5.Unification.UniFormsClosed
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

open SeedCore.V5.GaugeU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- The implemented Hamiltonian and its direction field. No balance or
constraint is assumed, including at the initial time. -/
structure FullHamiltonian (d : Model ι) (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop where
  skew : ∀ (s : World n ι) X Y, form d s X Y = -form d s Y X
  invertible : ∀ (s : World n ι) (X Y : Dir n ι), (∀ V, form d s X V = form d s Y V) → X = Y
  closed : ∀ (s : World n ι) X Y Z, changeForm X Y Z + changeForm Y Z X + changeForm Z X Y -
    form d s (moving X Y) Z - form d s (moving Y Z) X - form d s (moving Z X) Y = 0
  hamilton : ∀ (s : World n ι), valid s → ∀ t₀, ∃! z : ℝ → World n ι, z t₀ = s ∧ HamiltonPath d z
  cauchy : ∀ (s : World n ι), valid s → ∀ t₀, ∃! z, Certified d s t₀ z
  explicit : ∀ z : ℝ → World n ι, LocalSystem d z ↔ Motion d z
  noether : ∀ z : ℝ → World n ι, HamiltonPath d z → ∀ K h t u,
    testMoment d (z t) K h = testMoment d (z u) K h
  energy : ∀ (g : Gauge n) h (s : World n ι), Product.energy d (transform d g h s) =
    Product.energy d s
  form : ∀ (g : Gauge n) h (s : World n ι) X Y,
    Product.form d (transform d g h s) (reframeDirection d g h X) (reframeDirection d g h Y) =
      Product.form d s X Y
  covariant : ∀ (g : Gauge n) h t, Function.Commute (timeMap d t) (gaugeMap d g h)
  colour : ∀ (g : Gauge n) h (s : World n ι) x, gaussSU d (transform d g h s) x =
    g.val x * gaussSU d s x * (g.val x)ᴴ
  additive : ∀ (g : Gauge n) h (s : World n ι) x, gaussR d (transform d g h s) x = gaussR d s x
  temporal : ∀ (K : ℝ → Scalar n) (p : ℝ → Sites n → ℝ), Continuous K → Continuous p →
    ∀ (s : World n ι), valid s → ∀ t₀, ∃! z, FrameCertificate d K p s t₀ z
  changing : ∀ (K : ℝ → Scalar n) (p : ℝ → Sites n → ℝ), Continuous K → Continuous p →
    ∀ f l L a, Rates f l L a → ∀ z : ℝ → World n ι,
      (FramePath d (temporalGauge f L K) (a+p) (change d f l z) ↔ FramePath d K p z)

theorem one_hamiltonian (d : Model ι) : FullHamiltonian d n :=
  ⟨form_skew d,fun _ _ _ h => form_nondegenerate h,form_closed d,
   unique_Hamilton_path d,certified_cauchy d,local_equations d,fun _ h => noether d h,
   GaugeU.energy_invariant d,form_preserved d,gauge_time_commute d,
   GaugeU.gaussSU_covariant d,GaugeU.gaussR_invariant d,
   fun _ _ hk hp => global_moving hk hp d,fun _ _ hk hp _ _ _ _ hf => moving_gauge hk hp hf d⟩

end SeedCore.V5.Product
