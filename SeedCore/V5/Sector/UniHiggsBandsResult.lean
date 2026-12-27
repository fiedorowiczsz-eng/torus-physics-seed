import SeedCore.V5.Sector.UniHiggsBandsLimits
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

namespace SeedCore.V5.Response

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.V5.Polynomial (Measured measured_iff reading)
open Filter Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q a : ℝ}

namespace Bands

open SeedCore.V5.LightU (Site after_one after_two)

/-- The same initial state passes every algebraic alignment test for
both Yukawa couplings, any masses and any Wilson parameter. -/
theorem counterexample (hv : vacuum c) (hy : c.gY ≠ 0) (hq : q ≠ 0) (b : Mode) :
    (∀ u, normSq u = 1 → Measured c b q u (seed q)) ∧
    (∀ x, diracDensity ((seed q).1.1 x) = 2 ∧ diracDensity ((seed q).1.2 x) = 2) ∧
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (seed q).2.1.1 = 0 ∧
    ∃! z : ℝ → RadialState twoSites, z 0 = seed q ∧ Solves c b q z ∧
      Certified (quartet c b q) (toWorld (seed q)) 0 (toWorld ∘ z) ∧
      (∀ t, LockU.Fixed (toWorld (z t)) ∧ Law (quartet c b q) (toWorld (z t))) ∧
      (∀ x, drive c b z x 0 = 0 ∧ kg c b (z 0).1.1 (z 0).1.2 (z 0).2.2.1 x = 0) ∧
      Starts c b z ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x, drive c b z x t ≠ 0 ∧ (z t).2.2.1 x ≠ 1) := by
  obtain ⟨z,⟨hi,hz⟩,hu⟩ := radial_global c b q (seed q) 0
  have hc := radial_certificate hz hi
  have hs := starts hz hi hv hq
  refine ⟨fun _ h => measure hv b q h,fun x => ⟨(tests b x).2.1,(tests b x).2.2.1⟩,pure q,
    z,⟨hi,hz,hc,fun t => ⟨lock_in_fix _,hc.zero_constraints (law _ _ _) t⟩,?_,hs,
    leaves hs hy⟩,fun y h => hu _ ⟨h.1,h.2.1⟩⟩
  intro x
  rw [drive,hi]
  exact ⟨empty_source _ _ _,kg_zero hv b x⟩

def AllTestsFreeze (c : Couplings) (b : Mode) (q : ℝ) (u : SeedPair) : Prop :=
  ∀ s : RadialState twoSites, Law (quartet c b q) (toWorld s) →
    s.2.2.1 = 1 → s.2.2.2 = 0 → Measured c b q u s →
    ∀ z, Solves c b q z → z 0 = s → ∀ t, (z t).2.2.1 = 1

theorem all_tests_freeze_iff (hv : vacuum c) (b : Mode) (hq : q ≠ 0)
    {u : SeedPair} (hu : normSq u = 1) :
    AllTestsFreeze c b q u ↔ c.gY = 0 := by
  constructor
  · intro h
    by_contra hy
    obtain ⟨hm,_,_,z,⟨hi,hz,_,_,_,_,ht⟩,_⟩ := counterexample hv hy hq b
    have hh := h _ (law _ _ _) rfl rfl (hm _ hu) z hz hi
    obtain ⟨t,htt⟩ := ht.exists
    exact (htt 0).2 (congrFun (hh t) 0)
  · intro hy s _ hφ hπ _ z hz hi t
    have H := (solves_iff _ _ _ _).mp hz
    subst s
    exact congrFun (H.frozen_of_zeroY hφ hπ hy hv).1 t

end Bands

end SeedCore.V5.Response
