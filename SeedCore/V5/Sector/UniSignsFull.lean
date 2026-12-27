import SeedCore.V5.Sector.UniSignsAlign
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

namespace SeedCore.V5.SignLock

open SeedCore.V5.Product SeedCore.V5.Product.Flavour SeedCore.V5.SpinU SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (axis currentAligned densityAligned scalarBalanced)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}

theorem radius_criterion {d : Model (Fin 2)} (hm : d.c.m = 0) (hr : d.c.r = 0)
    (hy : d.c.gY = 0) {z : ℝ → Duo n} (hz : Motion d z) (hu : valid (z 0))
    (hi : mirror (z 0) = z 0)
    (hφ : (z 0).1.1.2 = fun _ => fromSeed pole) (hπ : (z 0).2.1.2 = 0) :
    (∀ t, (z t).1.1.2 = (fun _ => fromSeed pole) ∧ (z t).2.1.2 = 0) ↔ RadialU.vacuum d.c := by
  have ha (t : ℝ) : AxialFields (z t) := by
    have h := (fixed _).mp (invariant_set hm hr hy hz hi t)
    exact ⟨h.links,h.higgs,h.momentum⟩
  have he := rest_iff_drive (higgs_motion hz) hu ha ((pole_rest_iff _).mpr ⟨hφ,hπ⟩)
  simp only [pole_rest_iff,radialDrive,sourceY,Model.y,hy,zero_mul,Finset.sum_const_zero,
    mul_zero,neg_zero] at he
  rw [he]
  exact ⟨fun h => (restoring_one_iff _).mp (h 0 0).symm,
    fun h _ _ => ((restoring_one_iff _).mpr h).symm⟩

open SeedCore.V5.Slab

theorem initial (h : Even (n 0)) (v : ℝ) : mirror (start h v) = start h v := by
  apply (fixed _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a x
    exact (one_mul _).trans (mul_one _).symm
  · intro a x
    exact ⟨0,(zero_smul _ _).symm⟩
  · intro x
    exact ⟨1,(one_smul _ _).symm⟩
  · intro x
    exact ⟨0,(zero_smul _ _).symm⟩
  · intro x
    change Split (colours (members (kick v).1 0) ((parity h).site x))
    simp [Split,colours,members,kick,seedMatter,both_eval,plus,minus]
  · intro x
    change Dual (colours (members (kick v).1 1) ((parity h).site x))
    simp [Dual,colours,members,kick,seedMatter,both_eval,plus,minus,Slab.flip,rev]

def take (u : SeedPair) (s : Duo n) := join u (readP s) (readD s)

structure InSlice (c : Couplings) (b : Mode) (q : ℝ) (s : Duo n) : Prop where
  fixed_point : mirror s = s
  chiral : Shape s
  aligned : SpinU.Aligned (duo c b q) s
  balanced : ∀ i, scalarBalanced pole c.lam c.v ((duo c b q).y i) (s.1.2.2 i)
  split : PairN.Split (readP s) (readD s)
  observed : ∀ u, normSq u = 1 → currentAligned u 0 (embed u q s.1.2.1) (take u s) ∧
    densityAligned u (take u s) ∧ scalarBalanced u c.lam c.v 0 (take u s)

theorem slice {z : ℝ → Duo n} (hm : c.m = 0) (hr : c.r = 0) (hy : c.gY = 0)
    (hv : RadialU.vacuum c) (hz : Motion (duo c b q) z)
    (hi : mirror (z 0) = z 0) (t : ℝ) : InSlice c b q (z t) := by
  obtain ⟨hs,ha,hk,ht⟩ := propagates (d := duo c b q) hm hr hy hv hz hi t
  exact ⟨(fixed _).mpr hs,hs,ha,hk,hs.branches,ht q⟩

end SeedCore.V5.SignLock
