import SeedCore.V5.Witness.SlabSignal
import SeedCore.V5.Witness.SlabOscillator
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

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.L4_DiracWilsonWellPosed (diracWilsonCurrent_pointwise_bound)
open Real (pi)

theorem bound_shift (P : DiracField twoSites) :
    diracDensity (P 0) + diracDensity (P (after 0 0)) ≤ ∑ y, diracDensity (P y) := by
  let s : Finset Site := {0,after 0 0}
  have hh : ∑ y ∈ s, diracDensity (P y) ≤ ∑ y, diracDensity (P y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
      unfold diracDensity normSq
      positivity
  simpa only [s,Finset.sum_insert (Finset.notMem_singleton.mpr shifted_ne.symm),
    Finset.sum_singleton] using hh

theorem pair_bound (r q : ℝ) (A : LinkArray twoSites) (v : DiracField twoSites)
    (h : ∑ y, diracDensity (v y) = 1) :
    |diracWilsonCurrent r q A v 2 0 - diracWilsonCurrent r q A v 2 (after 0 0)| ≤
      1 + |r| := by
  have hh (x : Site) : |diracWilsonCurrent r q A v 2 x| ≤
      (1+|r|)*diracDensity (v x) := by
    refine (diracWilsonCurrent_pointwise_bound r q A v 2 x).trans ?_
    rw [after_two]
    exact le_of_eq (by ring)
  refine (abs_sub _ _).trans ((add_le_add (hh _) (hh _)).trans ?_)
  rw [← mul_add]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ((bound_shift v).trans h.le)
    (by positivity : 0 ≤ 1 + |r|)

def ceilingJ (r q : ℝ) := |q| * (2*(1+|r|))

theorem estimate (r q : ℝ) (w : Variables)
    (hp : ∑ y, diracDensity (up w.1 y) = 1)
    (hd : ∑ y, diracDensity (up (flip w.1) y) = 1) :
    |drive r q w| ≤ ceilingJ r q := by
  simp only [drive,J,twoSpeciesCurrent,← mul_sub]
  rw [sub_sub_sub_comm,abs_mul,ceilingJ,two_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (pair_bound r q _ _ hd) (pair_bound r (-q) _ _ hp))) (abs_nonneg _)

theorem rotating_estimate {m r q : ℝ} {w : ℝ → Variables} (hw : Dynamics m r q w)
    (hn : ∑ y, diracDensity (up (w 0).1 y) = 1) :
    |2 * induction (w (pi/4)) - rate (w 0)| ≤ ceilingJ r q * (pi/4) := by
  refine quarter_turn (B := fun s => induction (w s)) (V := fun s => rate (w s))
    (J := fun s => drive r q (w s)) (flux_velocity hw) (field_equation hw) ?_
  intro t
  exact estimate r q (w t) ((massive_norms hw t).1.trans hn)
    ((massive_norms hw t).2.trans hn)

end SeedCore.V5.Slab
