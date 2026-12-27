import SeedCore.V5.Witness.TwistAlignment
import SeedCore.V5.Witness.TwistMaxwell
import SeedCore.V5.Witness.PairNBridge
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

open SeedCore.V5.B1Restrict
open SeedCore.V5.B1Bridge (axisState axis_physical G)

variable {a : SeedPair} {q C : ℝ}

theorem Orbit.scalar_gauss (s : Orbit (strength q C)) (ha : normSq a = 1) (t : ℝ) :
    jrGauss a q 0
      (join a (s.sample t).1.2 (s.sample t).1.1,(s.sample t).2.1,(s.sample t).2.2) = 0 := by
  have he := jrGauss_twoSpecies ha q (s.sample t).2.2 (s.sample t).1.2 (s.sample t).1.1
  funext x
  simpa [jrGauss] using congrFun (he.trans (s.neutral t)) x

theorem Orbit.matrix_gauss (s : Orbit (strength q C)) (ha : normSq a = 1) (hq : q ≠ 0)
    (t : ℝ) (x : Pt) :
    G q (axisState a q (join a (s.sample t).1.2 (s.sample t).1.1)
      (s.sample t).2.1 (s.sample t).2.2) x = 0 := by
  let ψ := join a (s.sample t).1.2 (s.sample t).1.1
  have hd : densityAligned a ψ :=
    (densityAligned_iff ha _ _).mpr (orthogonal (amplitude s C t))
  have hg := (gauss_axis_iff ha hq 0 ψ (s.sample t).2.1 (s.sample t).2.2).mpr
    ⟨s.scalar_gauss ha t,hd⟩
  have hz : axisSite (n := box) a 0 = 0 := by funext y; simp [axisSite]
  rw [hz] at hg
  exact (SeedCore.V5.B1Bridge.G_iff (q := q)
    (axisState a q ψ (s.sample t).2.1 (s.sample t).2.2) (axis_physical ha q _ _ _)).mpr hg x

theorem Orbit.populated (s : Orbit (strength q C)) (hC : 0 < C) (t : ℝ) (x : Pt) :
    diracDensity ((s.sample t).1.2 x) = C^2 ∧ diracDensity ((s.sample t).1.1 x) = C^2 ∧
    (s.sample t).1.2 x ≠ 0 ∧ (s.sample t).1.1 x ≠ 0 := by
  have he (b : Bool) : diracDensity (particle b (amplitude s C t) x) = C^2 := by
    rw [density,modulus]
  have hn (b : Bool) : particle b (amplitude s C t) x ≠ 0 := by
    intro hz
    have hh := he b
    rw [hz] at hh
    simp [diracDensity,normSq] at hh
    exact (pow_pos hC 2).ne hh
  exact ⟨he true,he false,hn true,hn false⟩

end SeedCore.V5.Twist
