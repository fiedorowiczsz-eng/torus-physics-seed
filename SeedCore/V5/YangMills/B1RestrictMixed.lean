import SeedCore.V5.YangMills.B1RestrictComponents

/-!
# Prąd poprzeczny w dwóch rzeczywistych składowych

Różnica sprzężonych współczynników mieszanych jest niezależna od
potencjału. Faza łącza jedynie obraca parę składowych. Przy sprawdzaniu
warunku nie wolno odrzucić żadnej z nich.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {u : SeedPair} {K : Mat2}

theorem mixed_real_part (e c a b p d : ℂ) (k : ℝ) :
    (Complex.I * (e * ((k : ℂ) * p + star c * b) +
      star e * (c * a + -(k : ℂ) * d))).re =
      k * (Complex.I * (e * p - star e * d)).re +
      (c * (Complex.I * star e * (a - star b))).re := by
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def mixedDefect (r : ℝ) (P D : DiracField n) (a : Fin 3) (x : Sites n) : ℂ :=
  mixedCoeff r a (P x) (D (after a x)) - star (mixedCoeff r a (D x) (P (after a x)))

theorem current_mixed (hu : normSq u = 1) (hK : IsSu2Alg K) (r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) (a : Fin 3) (x : Sites n) :
    jrCurrent K r (embed u q A) (join u P D) a x =
      axis u K * jrCurrent (blochHiggs u) r (embed u q A) (join u P D) a x +
      (inFrame u K 0 1 * (Complex.I * star (gridLink q A a x) * mixedDefect r P D a x)).re := by
  have he : star (gridLink (-q) A a x) = gridLink q A a x := by
    simp only [gridLink, neg_mul, phase_neg, star_star]
  have hh : jrCurrent (blochHiggs u) r (embed u q A) (join u P D) a x =
      (Complex.I * (gridLink q A a x * linkCoeff r P a x -
        star (gridLink q A a x) * linkCoeff r D a x)).re := by
    rw [jrCurrent_all_generators hu]
    simp [he, inFrame_higgs hu, diag₂, sub_eq_add_neg]
  rw [hh, jrCurrent_all_generators hu]
  simp only [he, (inFrame_diagonal hu hK).1, (inFrame_diagonal hu hK).2,
    inFrame_star hu hK]
  exact mixed_real_part _ _ _ _ _ _ _

theorem currentAligned_iff (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (P D : DiracField n) :
    currentAligned u r (embed u q A) (join u P D) ↔
      ∀ a x, mixedCoeff r a (P x) (D (after a x)) =
        star (mixedCoeff r a (D x) (P (after a x))) := by
  constructor
  · intro h a x
    have hz : Complex.I * star (gridLink q A a x) * mixedDefect r P D a x = 0 := by
      apply (offdiag_zero_iff hu _).mp
      intro L hL
      have hh := h a x L hL
      rw [current_mixed hu hL, add_eq_left] at hh
      exact hh
    have hn : star (gridLink q A a x) ≠ 0 := by
      intro h₀
      have hh := gridLink_unit q A a x
      rw [h₀,zero_mul] at hh
      exact zero_ne_one hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero Complex.I_ne_zero hn))
  · intro h a x L hL
    rw [current_mixed hu hL, mixedDefect, h, sub_self, mul_zero, mul_zero, Complex.zero_re, add_zero]

theorem currentAligned_intrinsic (hu : normSq u = 1) {v : SeedPair} (hv : normSq v = 1)
    (r q p : ℝ) (A B : LinkArray n) (P D : DiracField n) :
    currentAligned u r (embed u q A) (join u P D) ↔
    currentAligned v r (embed v p B) (join v P D) := by
  rw [currentAligned_iff hu, currentAligned_iff hv]

theorem gauss_components (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0)
    (b : Sites n → ℝ) (P D : DiracField n) (A E : LinkArray n) :
    gaussLaw q (axisSite u b) (embed u q A) (axisLinks u E) (constantHiggs u) 0 (join u P D) ↔
      (∀ x, divergence E x = q * (diracDensity (D x) - diracDensity (P x) - b x)) ∧
      ∀ x, diracInner (P x) (D x) = 0 := by
  rw [show constantHiggs (n := n) u = fun _ => blochHiggs u from rfl,
    gauss_axis_iff hu hq, densityAligned_iff hu]
  refine and_congr ?_ Iff.rfl
  rw [funext_iff]
  refine forall_congr' fun x => ?_
  simp only [jrGauss, join, jrChargeDensity_mix hu, Pi.zero_apply]
  constructor <;> intro h <;> linarith

end SeedCore.V5.B1Restrict
