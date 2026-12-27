import SeedCore.V5.Unification.UniInitial
import SeedCore.V5.Unification.WardUGauss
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

open scoped ENat

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- A certificate for a curve whose variational and local formulations
are both available. Uniqueness quantifies over all motions. -/
structure Certified (d : Model ι) (s : World n ι) (t₀ : ℝ) (z : ℝ → World n ι) : Prop where
  start : z t₀ = s
  valid_all : ∀ t, valid (z t)
  evolves : Motion d z
  local_eq : LocalSystem d z
  variational : HamiltonPath d z
  unique : ∀ y, y t₀ = s → Motion d y → y = z
  unique_local : ∀ y, y t₀ = s → LocalSystem d y → y = z
  regular : ContDiff ℝ 2 z
  stable : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 1 ≤ C ∧ ∀ y, Motion d y → ‖y 0 - z 0‖ * C < 1 →
      ∀ t ∈ Set.Icc (-T) T, ‖y t - z t‖ ≤ ‖y 0 - z 0‖ * C
  energy_all : ∀ t, energy d (z t) = energy d s
  number_all : ∀ t i, number ((z t).1.2.2 i) = number (s.1.2.2 i)
  total_all : ∀ t, particles d (z t) = particles d s
  colour : ∀ t x, gaussSU d (z t) x = gaussSU d s x
  additive : ∀ t x, gaussR d (z t) x = gaussR d s x
  propagate : ∀ t, Law d (z t) ↔ Law d s

theorem certify {d : Model ι} {s : World n ι} {t₀ : ℝ} {z : ℝ → World n ι}
    (h₀ : z t₀ = s) (h : Motion d z) (u : ∀ t, valid (z t)) : Certified d s t₀ z := by
  have hl := (local_equations d z).mpr h
  subst s
  exact
    ⟨rfl,u,h,hl,(canonical_path d z).mpr ⟨u,h⟩,
     fun _ he hm => hm.equality h he,
     fun _ he hm => hm.equality hl he,
     h.regular,fun _ => initial_stability h,
     fun t => energy_constant d h t t₀,fun t => each_number d h t t₀,
     fun t => all_numbers d h t t₀,
     fun t => SeedCore.V5.WardU.gaussSU_conserved hl u t t₀,
     fun t => SeedCore.V5.WardU.gaussR_conserved hl t t₀,
     fun t => SeedCore.V5.WardU.law_iff hl u t t₀⟩

theorem Certified.zero_constraints {d : Model ι} {s : World n ι} {t₀ : ℝ}
    {z : ℝ → World n ι} (h : Certified d s t₀ z) (hs : Law d s) : ∀ t, Law d (z t) :=
  fun t => (h.propagate t).mpr hs

theorem Certified.fixed {d : Model ι} {s : World n ι} {t₀ : ℝ} {z : ℝ → World n ι}
    (h : Certified d s t₀ z) {S : World n ι → World n ι}
    (hS : ∀ w, (∀ t, valid (w t)) → LocalSystem d w → LocalSystem d (S ∘ w))
    (hfix : S s = s) : ∀ t, S (z t) = z t :=
  congrFun (h.unique_local _ ((congrArg S h.start).trans hfix)
    (hS z h.valid_all h.local_eq))

theorem Certified.commute {d : Model ι} {s : World n ι} {t₀ : ℝ} {z y : ℝ → World n ι}
    (h : Certified d s t₀ z) {S : World n ι → World n ι}
    (hS : ∀ w, (∀ t, valid (w t)) → LocalSystem d w → LocalSystem d (S ∘ w))
    (h' : Certified d (S s) t₀ y) : S ∘ z = y :=
  h'.unique_local _ (congrArg S h.start) (hS z h.valid_all h.local_eq)

end SeedCore.V5.Product
