import SeedCore.V5.Sector.UniHiggsDelay
import SeedCore.V5.Sector.UniHiggsSolutions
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

/-- The same neutral launch and the same zero initial local tests work for both
conventions. The responses are distinguished by a power of time. -/
theorem massive_counterexample (hv : vacuum c) (hy : c.gY ≠ 0) (hq : q ≠ 0)
    (hm : c.m ≠ 0 ∨ c.r ≠ 0) :
    ∃ a : ℝ, k q a ≠ 0 ∧ eff c q a ≠ 0 ∧
      SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (bias (n := n) a) = 0 ∧
      ∀ b : Mode,
      (∀ u, normSq u = 1 → Measured c b q u (preparation (n := n) a)) ∧
      ∃! z : ℝ → RadialState n, z 0 = preparation a ∧ Solves c b q z ∧
        Certified (quartet c b q) (toWorld (preparation a)) 0 (toWorld ∘ z) ∧
        (∀ t, LockU.Fixed (toWorld (z t)) ∧ Law (quartet c b q) (toWorld (z t))) ∧
        (∀ x, drive c b z x 0 = 0 ∧ kg c b (z 0).1.1 (z 0).1.2 (z 0).2.2.1 x = 0 ∧
         Jet (drive c b z x) (step b) (coefficient c q a b) ∧
         Jet (gap z x) (step b+2) (response c q a b)) ∧
        (∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ x, drive c b z x t ≠ 0 ∧ (z t).2.2.1 x ≠ 1) := by
  obtain ⟨a,hk,hM⟩ := choose_angle hq hm
  refine ⟨a,hk,hM,flat a,?_⟩
  intro b
  obtain ⟨z,⟨hi,hz⟩,hu⟩ := radial_global c b q (preparation (n := n) a) 0
  have hc := radial_certificate hz hi
  refine ⟨fun _ h => all_initial hv b q a h,z,⟨hi,hz,hc,
    fun t => ⟨lock_in_fix _,hc.zero_constraints (neutral c b q a) t⟩,?_,
    strict_change hz hi hv hy hk hM⟩,fun y h => hu _ ⟨h.1,h.2.1⟩⟩
  intro x
  refine ⟨?_,?_,source_limit hz hi x,radius_limit hz hi hv x⟩
  · rw [drive,hi]
    exact (data c b).2.2.2.2.2.2
  · rw [hi]
    exact initial_zero hv b x

/-- Under a vacuum potential and nonzero charge, neutrality and initial
source cancellation force freezing for *every* such preparation precisely
at zero Yukawa coupling. The massless counterexample requires order six. -/
def Universal (c : Couplings) (b : Mode) (q : ℝ) :=
  ∀ s : RadialState twoSites, Law (quartet c b q) (toWorld s) →
    s.2.2.1 = 1 → s.2.2.2 = 0 →
    (∀ x, source c b (s.1.1 x) (s.1.2 x) = 0) →
    ∀ z, Solves c b q z → z 0 = s → ∀ t, (z t).2.2.1 = 1

theorem universal_iff (hv : vacuum c) (b : Mode) (hq : q ≠ 0) :
    Universal c b q ↔ c.gY = 0 := by
  constructor
  · intro h
    by_contra hy
    by_cases hm : c.m ≠ 0 ∨ c.r ≠ 0
    · obtain ⟨a,_,_,_,ha⟩ := massive_counterexample (n := twoSites) hv hy hq hm
      obtain ⟨z,⟨hi,hz,_,_,_,ht⟩,_⟩ := (ha b).2
      have hh := h _ (neutral _ _ _ a) rfl rfl (fun x => (data _ _).2.2.2.2.2.2) z hz hi
      obtain ⟨t,htt⟩ := ht.exists
      exact (htt 0).2 (congrFun (hh t) 0)
    · push Not at hm
      obtain ⟨z,⟨hi,hz,_,_,h₀,_,_,_,ht⟩,_⟩ := late_higgs c b q hm.1 hm.2 hv hy hq
      have hh := h _ (initial_law c b q) rfl rfl
        (fun x => by have hx := h₀ x; rw [driveY,hi] at hx; exact hx) z hz hi
      obtain ⟨t,htt⟩ := ht.exists
      exact (ne_of_gt htt.2.1) (congrFun (hh t) 0)
  · intro hy s _ hφ hπ _ z hz hi t
    have H := (solves_iff _ _ _ _).mp hz
    subst s
    exact congrFun (H.frozen_of_zeroY hφ hπ hy hv).1 t

end SeedCore.V5.Response
