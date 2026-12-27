import SeedCore.V5.YangMills.B1RestrictWard

/-!
# Elementy pozadiagonalne w dowolnej ramie Hopfa

Każdy z warunków poprzecznych wyrażamy przez jedną liczbę zespoloną.
Oba kierunki rzeczywiste testujemy rzeczywistymi generatorami SU(2).
Nie wystarcza sam rzut na kierunek Higgsa.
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


variable {n : Fin 3 → ℕ} {u : SeedPair} {K : Mat2}

theorem inFrame_higgs (hu : normSq u = 1) :
    inFrame u (blochHiggs u) = diag₂ 1 (-1) := by
  rw [inFrame, Matrix.mul_assoc, higgs_in_frame hu,
    ← Matrix.mul_assoc, (frame_su2 hu).1, Matrix.one_mul]

theorem inFrame_star (hu : normSq u = 1) (hK : IsSu2Alg K) :
    inFrame u K 1 0 = star (inFrame u K 0 1) :=
  (congrFun (congrFun (inFrame_alg hu hK).1 1) 0).symm

theorem inFrame_offdiag (hu : normSq u = 1) (z : ℂ) :
    ∃ L, IsSu2Alg L ∧ inFrame u L 0 1 = z := by
  let T : Mat2 := !![0,z; star z,0]
  have ht : IsSu2Alg T := by
    constructor
    · ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, T]
    · simp [T, Matrix.trace_fin_two]
  refine ⟨_,conjugate_alg (U := frame u) ⟨(frame_su2 hu).1,(frame_su2 hu).2.1⟩ ht,?_⟩
  rw [inFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (frame_su2 hu).1,
    Matrix.one_mul, Matrix.mul_assoc, (frame_su2 hu).1, Matrix.mul_one]
  rfl

theorem offdiag_zero_iff (hu : normSq u = 1) (z : ℂ) :
    (∀ L, IsSu2Alg L → (inFrame u L 0 1 * z).re = 0) ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨K,hK,h₁⟩ := inFrame_offdiag hu 1
    obtain ⟨L,hL,h₂⟩ := inFrame_offdiag hu Complex.I
    apply Complex.ext
    · simpa only [h₁, one_mul, Complex.zero_re] using h K hK
    · simpa [h₂] using h L hL
  · rintro rfl L _
    rw [mul_zero, Complex.zero_re]

/-- Wszystkie amplitudy lokalne w tej samej ramie Hopfa. -/
theorem mixed_inner (u : SeedPair) (K : Mat2) (P D Q R : DiracSpinor) :
    jrInner (mix u P D) (isoActSpinor K (mix u Q R)) =
      (inFrame u K 0 0 * diracInner P Q + inFrame u K 0 1 * diracInner P R) +
      (inFrame u K 1 0 * diracInner D Q + inFrame u K 1 1 * diracInner D R) := by
  have move (X Y : IsoSpinor) :
      jrInner (isoActSpinor (frame u) X) Y = jrInner X (isoActSpinor (frame u)ᴴ Y) := by
    rw [jrInner_adj, Matrix.conjTranspose_conjTranspose]
  rw [mix_as_iso, mix_as_iso, move, ← actSpinor_mul, ← actSpinor_mul]
  change jrInner ![P,D] (isoActSpinor (inFrame u K) ![Q,R]) = _
  simp only [jrInner, Fin.sum_univ_two, actSpinor_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, diracInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, pairInner_add_right, pairInner_smul_right]
  ring

theorem mixed_inner_re (hu : normSq u = 1) (hK : IsSu2Alg K)
    (P D Q R : DiracSpinor) (h : star (diracInner P R) = diracInner D Q) :
    (jrInner (mix u P D) (isoActSpinor K (mix u Q R))).re =
      axis u K * ((diracInner P Q).re - (diracInner D R).re) +
      2 * (inFrame u K 0 1 * diracInner P R).re := by
  rw [mixed_inner, (inFrame_diagonal hu hK).1, (inFrame_diagonal hu hK).2,
    inFrame_star hu hK, ← h, ← star_mul' (inFrame u K 0 1) (diracInner P R)]
  simp only [Complex.star_def, Complex.conj_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_zero]
  ring

theorem colour_mixed (hu : normSq u = 1) (hK : IsSu2Alg K) (P D : DiracSpinor) :
    colourDensity K (mix u P D) =
      axis u K * (diracDensity P - diracDensity D) +
      2 * (inFrame u K 0 1 * diracInner P D).re := by
  have h : star (diracInner P D) = diracInner D P := by
    simp only [diracInner, star_add, pairInner_conj]
  rw [colourDensity, mixed_inner_re hu hK P D P D h, diracInner_self, diracInner_self,
    Complex.ofReal_re, Complex.ofReal_re]

theorem colour_axis (hu : normSq u = 1) (P D : DiracSpinor) :
    colourDensity (blochHiggs u) (mix u P D) = diracDensity P - diracDensity D := by
  rw [colour_mixed hu (axis_alg u), axis_self hu, inFrame_higgs hu]
  simp [diag₂]

theorem axial_mixed (hu : normSq u = 1) (hK : IsSu2Alg K) (P D : DiracSpinor) :
    axialSource K (mix u P D) =
      axis u K * ((diracInner P (axial P)).re - (diracInner D (axial D)).re) +
      2 * (inFrame u K 0 1 * diracInner P (axial D)).re := by
  rw [axialSource, onSpin_mix axial_linear, mixed_inner_re hu hK _ _ _ _ (axial_hermitian P D)]

theorem densityAligned_iff (hu : normSq u = 1) (P D : DiracField n) :
    densityAligned u (join u P D) ↔ ∀ x, diracInner (P x) (D x) = 0 := by
  constructor
  · intro h x
    apply (offdiag_zero_iff hu _).mp
    intro L hL
    have hh := h x L hL
    rw [join, colour_mixed hu hL, colour_axis hu] at hh
    linarith
  · intro h x L hL
    rw [join, colour_mixed hu hL, colour_axis hu, h]
    simp

theorem scalarBalanced_iff (hu : normSq u = 1) (lam v gY : ℝ) (P D : DiracField n) :
    scalarBalanced u lam v gY (join u P D) ↔
      ∀ x, 4 * lam * (1 - v ^ 2) =
        gY * ((diracInner (D x) (axial (D x))).re - (diracInner (P x) (axial (P x))).re) ∧
        (gY = 0 ∨ diracInner (P x) (axial (D x)) = 0) := by
  constructor
  · intro h x
    have hh := h x (blochHiggs u) (axis_alg u)
    rw [scalarResidual, join, axial_mixed hu (axis_alg u), axis_self hu, inFrame_higgs hu] at hh
    simp [diag₂] at hh
    refine ⟨by linarith, or_iff_not_imp_left.mpr fun hg => ?_⟩
    apply (offdiag_zero_iff hu _).mp
    intro L hL
    have hv := h x L hL
    rw [scalarResidual, join, axial_mixed hu hL] at hv
    suffices hx : gY * (inFrame u L 0 1 * diracInner (P x) (axial (D x))).re = 0 from
      (mul_eq_zero.mp hx).resolve_left hg
    linear_combination (hv - axis u L * hh) / 2
  · intro h x L hL
    rw [scalarResidual, join, axial_mixed hu hL, (h x).1]
    rcases (h x).2 with h₁ | h₂
    · rw [h₁]
      ring
    · rw [h₂, mul_zero, Complex.zero_re]
      ring

end SeedCore.V5.B1Restrict
