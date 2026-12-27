import SeedCore.V5.Sector.JetMeasured
import SeedCore.V5.Sector.JetAlternatives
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

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.B1Restrict (axis mixedDefect densityAligned currentAligned
  scalarBalanced densityAligned_iff currentAligned_iff mixed_inner_re
  axis_alg axis_self inFrame_higgs offdiag_zero_iff)

open SeedCore.V5.JetFinite

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

/-- The whole input is the static state s. No orbit enters the test. -/
def PassesPair (c : Couplings) (b : Mode) (q : ℝ) (N : ℕ) (s : RadialState n) :=
  ∀ j : Meter n, ∀ k ≤ N, ((along (system c b q))^[k] (reading c b j)) s = 0

/-- An exact criterion on a projected *single* doublet. It may fail even
    when each individual flavour of the product system is aligned. -/
theorem finite_pair_test (c : Couplings) (b : Mode) (q : ℝ) :
    ∃ N : ℕ, ClosesAt (system (n := n) c b q) (reading c b) N ∧
      ∀ (s : RadialState n) (a : ℝ) (z : ℝ → World n Four),
      Motion (quartet c b q) z → z a = toWorld s →
      ∀ u, normSq u = 1 →
      ((∀ t, Measured c b q u (observe (z t))) ↔ PassesPair c b q N s) ∧
      (¬PassesPair c b q N s → ∀ T : Set ℝ, IsCompact T →
       {t ∈ T | Measured c b q u (observe (z t))}.Finite) := by
  let _ : IsNoetherianRing (generated (n := n) q) := isNoetherianRing_of_fg (generated_fg q)
  have hd := closed (n := n) c b q
  obtain ⟨N,hN⟩ := hd.exists_closesAt (f := reading c b) (reading_mem c b q)
  refine ⟨N,hN,?_⟩
  intro s a z hz hi u hu
  obtain ⟨hr,hs⟩ := locked_solution hz hi
  have he := hN.test hr a
  rw [hs] at he
  refine ⟨(forall_congr' (fun t => measured_iff c b q hu (observe (z t)))).trans he,?_⟩
  intro hn T hT
  refine (hd.finite_zero_times (reading_mem c b q) hr (mt he.mp hn) hT).subset ?_
  rintro t ⟨ht,hm⟩
  exact ⟨ht,(measured_iff c b q hu _).mp hm⟩

/-- The order bounds can be chosen once for the whole torus and all
initial data. The two measurements use the actual conventions of 36A. -/
theorem three_tests (c : Couplings) (q : ℝ) :
    ∃ N M : ℕ, ∀ (s : RadialState n) (a : ℝ) (z : ℝ → World n Four),
      Motion (quartet c .chiral q) z → z a = toWorld s →
      ∀ u, normSq u = 1 →
      ((∀ t, let w := observe (z t)
             let X := join u w.1.1 w.1.2
             currentAligned u c.r (embed u q w.2.1.1) X ∧ densityAligned u X ∧
             scalarBalanced u c.lam c.v c.gY X ∧
             (z t).1.1.2 = radialField s.2.2.1 ∧ (z t).2.1.2 = 0) ↔
       PassesPair c .chiral q N s ∧ Passes c .chiral q M s) := by
  obtain ⟨N,_,hN⟩ := finite_pair_test (n := n) c .chiral q
  obtain ⟨M,hM⟩ := finite_higgs_test (n := n) c .chiral q
  refine ⟨N,M,?_⟩
  intro s a z hz hi u hu
  rw [← (hN s a z hz hi u hu).1,← hM s a z hz hi]
  constructor
  · intro h
    exact ⟨fun t => ⟨(h t).1,(h t).2.1,(h t).2.2.1⟩,fun t => (h t).2.2.2⟩
  · rintro ⟨h,g⟩ t
    exact ⟨(h t).1,(h t).2.1,(h t).2.2,g t⟩

end SeedCore.V5.Polynomial
