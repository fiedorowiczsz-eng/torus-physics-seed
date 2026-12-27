import SeedCore.V5.Sector.JetOrigin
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

/-- Simultaneous solution with unrestricted uniqueness in both models.
    The reduced solution is unique before imposing the extra tests. -/
structure Common (c : Couplings) (u : SeedPair) (q : ℝ) (W : (ℝ → Phase n) → Prop)
    (s : RadialState n) (r : ℝ → RadialState n) : Prop where
  start : r 0 = s
  solves : Solves c .chiral q r
  full : Certified (quartet c .chiral q) (toWorld s) 0 (toWorld ∘ r)
  gauss : ∀ t, Law (quartet c .chiral q) (toWorld (r t))
  spin : Emission c u q r
  compatible : Coincide u q W r
  unique : ∀ z, z 0 = oldState u q s → W z → z = oldState u q ∘ r

variable {W : (ℝ → Phase n) → Prop} {s : RadialState n} {r : ℝ → RadialState n}

theorem common_iff (hu : normSq u = 1) (hq : q ≠ 0) (hr : Solves c .chiral q r)
    (hi : r 0 = s) (hW : ∃! z, z 0 = oldState u q s ∧ W z) :
    Common c u q W s r ↔ Coincide u q W r := by
  refine ⟨Common.compatible,fun h => ?_⟩
  refine ⟨hi,hr,radial_certificate hr hi,?_,em_static hu hr h.1,h,?_⟩
  · intro t
    exact (gauss_readout hu .chiral _).mpr ((zero_old_iff hu hq (r t)).mp (h.2.2 t)).1
  · intro z hz hm
    exact hW.unique ⟨hz,hm⟩ ⟨congrArg (oldState u q) hi,h.2.1⟩

theorem common_wilson_iff {N : Orders} (hN : Adequate c q n N)
    (hu : normSq u = 1) (hq : q ≠ 0) (hr : Solves c .chiral q r) (hi : r 0 = s) :
    Common c u q (B1Bridge.motion c q) s r ↔ Origin c q N u s ∧ ZeroFlux c q N s := by
  subst s
  have hp := B1Bridge.axis_physical hu q (emitted u (r 0)).1 (r 0).2.1.1 (r 0).2.1.2
  exact (common_iff hu hq hr rfl (B1Bridge.global hq c 0 _ hp)).trans
    ((transfer_wilson hu hq hr).trans (and_congr ((hN r hr).2 u hu) (hN r hr).1))

theorem common_cap_iff {N : Orders} (hN : Adequate c q n N)
    (hu : normSq u = 1) (hq : q ≠ 0) (hr : Solves c .chiral q r) (hi : r 0 = s)
    (hs : capSmall u c.m c.r c.gY q (emitted u s)) :
    Common c u q (B1General.motion c (capEnergy q) q) s r ↔ Origin c q N u s := by
  subst s
  have hp := B1Bridge.axis_physical hu q (emitted u (r 0)).1 (r 0).2.1.1 (r 0).2.1.2
  obtain ⟨z,hz,hw,hy,_⟩ := B1Cap.global hq c 0 _ hp
  refine (common_iff hu hq hr rfl ⟨z,⟨hz,hw⟩,fun y h => hy y h.1 h.2⟩).trans ?_
  exact (transfer_cap_small hu hq hr hs).trans ((hN r hr).2 u hu)

/-- No temporal hypotheses. The two equivalences hold for actual full
trajectories launched independently in the compared theories. -/
theorem initial_transfer (c : Couplings) (q : ℝ) (hq : q ≠ 0) :
    ∃ N : Orders, ∀ u, normSq u = 1 → ∀ s : RadialState n,
      ∃! r : ℝ → RadialState n, r 0 = s ∧ Solves c .chiral q r ∧
        Certified (quartet c .chiral q) (toWorld s) 0 (toWorld ∘ r) ∧
        (Common c u q (B1Bridge.motion c q) s r ↔ Origin c q N u s ∧ ZeroFlux c q N s) ∧
        (capSmall u c.m c.r c.gY q (emitted u s) →
         (Common c u q (B1General.motion c (capEnergy q) q) s r ↔ Origin c q N u s)) := by
  obtain ⟨N,hN⟩ := orders_exist (n := n) c q
  refine ⟨N,?_⟩
  intro u hu s
  obtain ⟨r,⟨hi,hr⟩,hr'⟩ := radial_global c .chiral q s 0
  exact ⟨r,⟨hi,hr,radial_certificate hr hi,common_wilson_iff hN hu hq hr hi,
    common_cap_iff hN hu hq hr hi⟩,fun y h => hr' y ⟨h.1,h.2.1⟩⟩

end SeedCore.V5.Polynomial
