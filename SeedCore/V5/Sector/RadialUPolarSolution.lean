import SeedCore.V5.Sector.RadialUPolar
import SeedCore.V5.Sector.RadialUFrozen

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

namespace Polar

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m g ω : ℝ}

def field (m g ω : ℝ) (u : SeedPair) : ℝ → DiracField n :=
  fun t _ => spin m g ω t u

theorem block (hw : ω ^ 2 = m ^ 2 + g ^ 2) (r q : ℝ) (u : SeedPair) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => field m g ω u s x)
      ((-Complex.I) • radialDW .chiral m r g q 0 1 (field m g ω u t) x) t := by
  unfold field
  rw [radialDW, dw_uniform, Pi.one_apply, mul_one, massOp, eigen hw]
  exact spin_deriv m g ω t u

theorem zero_current (hw : ω ^ 2 = m ^ 2 + g ^ 2)
    (r q : ℝ) (u : SeedPair) (t : ℝ) (a : Fin 3) (x : Sites n) :
    diracWilsonCurrent r q 0 (field m g ω u t) a x = 0 :=
  current_same r q _ a x rfl (kinetic hw t u a)

theorem system {c : Couplings} (hv : vacuum c) (q : ℝ)
    (hw : ω ^ 2 = c.m ^ 2 + c.gY ^ 2) :
    LocalSystem (n := n) (quartet c .chiral q) (fun t =>
      frozen (field c.m c.gY ω pole t) (field c.m (-c.gY) (-ω) lower t) 0 0) := by
  have hn : (-ω) ^ 2 = c.m ^ 2 + (-c.gY) ^ 2 := by rw [neg_sq, neg_sq, hw]
  rw [local_frozen_iff]
  refine ⟨⟨block hw c.r (-q) pole, block hn c.r q lower, ?_, ?_⟩, ?_⟩
  · intro t a x
    simp only [Pi.zero_apply, neg_zero]
    exact hasDerivAt_const _ _
  · intro t a x
    simp only [Pi.zero_apply, magnetic_zero, twoSpeciesCurrent, zero_current hw,
      zero_current hn, sub_zero, mul_zero]
    exact hasDerivAt_const _ _
  · intro t x
    rw [(slope_one_iff c).mpr hv, source]
    unfold field
    rw [axial_moment _ _ _ _ pole_unit, axial_moment _ _ _ _ lower_unit]
    ring

/-- At every mass m and Wilson coefficient r there are neutral nonzero
chiral solutions with gY ≠ 0 and equal nonzero axial expectations. -/
theorem massive_balanced {c : Couplings} (hv : vacuum c) (hg : c.gY ≠ 0) (q : ℝ) :
    ∃ P D : ℝ → DiracField n,
      LocalSystem (quartet c .chiral q) (fun t => frozen (P t) (D t) 0 0) ∧
      (∀ t, Law (quartet c .chiral q) (frozen (P t) (D t) 0 0)) ∧
      ∀ t x, diracInner (P t x) (D t x) = 0 ∧ 0 < diracDensity (P t x) ∧
        diracDensity (P t x) = diracDensity (D t x) ∧
        moment .chiral (P t x) ≠ 0 ∧ moment .chiral (P t x) = moment .chiral (D t x) := by
  let w := Real.sqrt (c.m ^ 2 + c.gY ^ 2)
  have he : w ^ 2 = c.m ^ 2 + c.gY ^ 2 := Real.sq_sqrt (by positivity)
  have hp : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hn : (-w) ^ 2 = c.m ^ 2 + (-c.gY) ^ 2 := by rw [neg_sq, neg_sq, he]
  refine ⟨field c.m c.gY w pole, field c.m (-c.gY) (-w) lower, system hv q he, ?_, ?_⟩
  · intro t
    rw [frozen, law_lock_iff]
    funext x
    simp only [twoSpeciesGauss, field, density he t pole_unit, density hn t lower_unit, neg_sq]
    simp [divergence, diff]
  · intro t x
    unfold field
    rw [density he t pole_unit, density hn t lower_unit, neg_sq,
      axial_moment _ _ _ _ pole_unit, axial_moment _ _ _ _ lower_unit]
    exact ⟨orthogonal _ _ _ _, by positivity, rfl,
      mul_ne_zero (mul_ne_zero (by norm_num) hp.ne') hg, by ring⟩

end Polar

end SeedCore.V5.RadialU
