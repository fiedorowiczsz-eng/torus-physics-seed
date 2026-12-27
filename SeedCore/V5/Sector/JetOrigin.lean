import SeedCore.V5.Sector.JetCoincide
import SeedCore.V5.Sector.JetMeasuredFinite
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
open SeedCore.V5
open SeedCore.V5.B1Restrict (axisSite gauss_axis_iff capSmall capEnergy halfBranch)
open SeedCore.V5.B1Bridge (axisState axisPath G)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {c : Couplings} {q : ℝ}

/-- Three independent uniform orders suffice for the entire torus. -/
structure Orders where
  spin : ℕ
  radius : ℕ
  flux : ℕ

abbrev Panel (n : Fin 3 → ℕ) := Fin 3 × Fin 3 × Sites n

def readFlux (p : Panel n) := face p.1 p.2.1 p.2.2

def Origin (c : Couplings) (q : ℝ) (N : Orders) (u : SeedPair) (s : RadialState n) :=
  s.2.2.1 = 1 ∧ Passes c .chiral q N.radius s ∧ jrGauss u q 0 (emitted u s) = 0 ∧
  PassesPair c .chiral q N.spin s

def ZeroFlux (c : Couplings) (q : ℝ) (N : Orders) (s : RadialState n) :=
  ∀ p : Panel n, ∀ k ≤ N.flux,
    ((along (system c .chiral q))^[k] (readFlux p)) s = 0

def Adequate (c : Couplings) (q : ℝ) (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (N : Orders) :=
  ∀ r : ℝ → RadialState n, Solves c .chiral q r →
    (EveryFaceZero r ↔ ZeroFlux c q N (r 0)) ∧ ∀ u, normSq u = 1 →
    (AllTests c u q r ↔ Origin c q N u (r 0))

theorem face_criterion (r : ℝ → RadialState n) :
    EveryFaceZero r ↔ ∀ t p, readFlux p (r t) = 0 := by
  constructor
  · intro h t p
    unfold readFlux face
    rw [h t]
    rfl
  · intro h t
    funext a b x
    exact h t (a,b,x)

theorem unit_criterion {r : ℝ → RadialState n} (hr : Solves c .chiral q r) :
    UnitRadius r ↔ (r 0).2.2.1 = 1 ∧ ∀ t x, momentum x (r t) = 0 := by
  constructor
  · intro h
    exact ⟨(h 0).1,fun t x => congrFun (h t).2 x⟩
  · rintro ⟨hi,hp⟩ t
    exact ⟨((position_constant hr 0).mpr hp t).trans hi,funext (hp t)⟩

/-- Neither a solution nor a target axis occurs in the construction of
the three orders. The result asserts existence without an effective bound. -/
theorem orders_exist (c : Couplings) (q : ℝ) :
    ∃ N, Adequate c q n N := by
  have H := closed (n := n) c .chiral q
  obtain ⟨M,hM⟩ := finite_test _ _ (generated_fg q) H (reading c .chiral)
    (reading_mem c .chiral q)
  obtain ⟨N,hN⟩ := finite_test _ _ (generated_fg q) H momentum (generated_pi q)
  obtain ⟨K,hK⟩ := finite_test _ _ (generated_fg q) H readFlux
    (fun p => face_mem q p.1 p.2.1 p.2.2)
  refine ⟨⟨M,N,K⟩,?_⟩
  intro r hr
  refine ⟨(face_criterion r).trans (hK r hr 0),?_⟩
  intro u hu
  have hm := (forall_congr' (fun t => measured_iff c .chiral q hu (r t))).trans (hM r hr 0)
  rw [AllTests,Origin,unit_criterion hr,hN r hr 0,hm,and_assoc]
  rfl

end SeedCore.V5.Polynomial
