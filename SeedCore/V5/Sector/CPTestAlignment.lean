import SeedCore.V5.Sector.CPTestCharge
import SeedCore.V5.YangMills.B1RestrictMixed

/-!
# Kiedy para sprzężona jest wyrównana w algebrze SU(2)?

Zerowanie ładunku diagonalnego nie kontroluje poprzecznej gęstości ani
elementów skoku. Dla pary (C D, D) oba warunki redukują się do pojedynczych
zespolonych testów odpowiednio w każdym węźle i na każdym łączu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem C_overlap (v : DiracSpinor) :
    diracInner (chargeConj v) v = -2 * canonicalWedge v.1 v.2 := by
  simp only [diracInner, chargeConj, kramersAntipode, pairInner, Prod.fst_neg,
    Prod.snd_neg, star_neg, star_star, canonicalWedge]
  ring

theorem C_densityAligned_iff (hu : normSq u = 1) (D : DiracField n) :
    densityAligned u (join u (C D) D) ↔ ∀ x, canonicalWedge (D x).1 (D x).2 = 0 := by
  rw [densityAligned_iff hu]
  simp [C, C_overlap]

theorem C_axial (v : DiracSpinor) :
    axial (chargeConj v) = -chargeConj (axial v) := by
  apply Prod.ext <;>
    simp [axial, chargeConj, kramers_smul, kramers_neg]

theorem C_axial_overlap (v : DiracSpinor) :
    diracInner (chargeConj v) (axial v) = 0 := by
  simp only [diracInner, chargeConj, axial, kramersAntipode, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, pairInner, Prod.fst_neg, Prod.snd_neg, star_neg, star_star]
  ring

theorem C_axial_expectation (v : DiracSpinor) :
    (diracInner (chargeConj v) (axial (chargeConj v))).re =
      -(diracInner v (axial v)).re := by
  rw [C_axial, inner_neg_right, C_inner, Complex.neg_re, Complex.star_def, Complex.conj_re]

theorem C_scalarBalanced_iff (hu : normSq u = 1) (lam v gY : ℝ) (D : DiracField n) :
    scalarBalanced u lam v gY (join u (C D) D) ↔
      ∀ x, 4 * lam * (1 - v ^ 2) = 2 * gY * (diracInner (D x) (axial (D x))).re := by
  rw [scalarBalanced_iff hu]
  refine forall_congr' fun x => ?_
  simp only [C, C_axial_expectation, C_axial_overlap, or_true, and_true]
  ring_nf

theorem C_mixed_defect (r : ℝ) (a : Fin 3) (v w : DiracSpinor) :
    mixedCoeff r a (chargeConj v) w - star (mixedCoeff r a v (chargeConj w)) =
      2 * mixedCoeff r a (chargeConj v) w := by
  have he := C_mixed r a v (chargeConj w)
  rw [chargeConj_involutive] at he
  rw [he]
  ring

variable [∀ a, NeZero (n a)]

theorem C_currentAligned_iff (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n)
    (D : DiracField n) :
    currentAligned u r (embed u q A) (join u (C D) D) ↔
      ∀ a x, mixedCoeff r a (C D x) (D (after a x)) = 0 := by
  rw [currentAligned_iff hu]
  refine forall_congr' fun a => forall_congr' fun x => ?_
  rw [← sub_eq_zero, C, C, C_mixed_defect, mul_eq_zero]
  simp

/-- Ładunek diagonalny znika zawsze, pełny Gauss przy q ≠ 0 wymaga
dodatkowo proporcjonalności chiralności D oraz bezźródłowego E. -/
theorem C_gaussLaw_iff (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0)
    (A E : LinkArray n) (D : DiracField n) :
    gaussLaw q 0 (embed u q A) (axisLinks u E) (constantHiggs u) 0 (join u (C D) D) ↔
      divergence E = 0 ∧ ∀ x, canonicalWedge (D x).1 (D x).2 = 0 := by
  have hb : axisSite (n := n) u 0 = 0 := by funext x; simp [axisSite]
  have hg := gauss_components hu hq 0 (C D) D A E
  rw [hb] at hg
  rw [hg]
  simp [C, chargeConj_density, C_overlap, funext_iff]

/-- Żadne źródło poprzeczne nie jest ukryte w tej charakterystyce. -/
theorem C_generators (hu : normSq u = 1) {K : Mat2} (hK : IsSu2Alg K)
    (r q : ℝ) (A : LinkArray n) (D : DiracField n) (a : Fin 3) (x : Sites n) :
    jrCurrent K r (embed u q A) (join u (C D) D) a x =
      (inFrame u K 0 1 * (Complex.I * star (gridLink q A a x) *
        (2 * mixedCoeff r a (C D x) (D (after a x))))).re := by
  rw [current_mixed hu hK, (C_JR_currents hu r q A D).2.1, Pi.zero_apply, Pi.zero_apply,
    mul_zero, zero_add, mixedDefect]
  simp only [C, C_mixed_defect]

end SeedCore.V5.CPTest
