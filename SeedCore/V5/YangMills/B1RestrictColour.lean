import SeedCore.L5_JRCurrent

/-!
# Składowe w algebrze hermitowskiej SU(2)

Iloczyn ⟨K,L⟩ = Re tr(K L)/2 odpowiada generatorom o kwadracie 1.
Druga linia w ramie Hopfa ma wartość własną −1 oraz ładunek +q.
Rachunek obejmuje wszystkie generatory, także poprzeczne.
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
open SeedCore.L5_JRCurrent
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair} {K : Mat2}

def colourPair (K L : Mat2) : ℝ := (K * L).trace.re / 2

def axis (u : SeedPair) (K : Mat2) : ℝ := colourPair K (blochHiggs u)

theorem colourPair_symm (K L : Mat2) : colourPair K L = colourPair L K := by
  rw [colourPair, Matrix.trace_mul_comm, colourPair]

theorem colourPair_smul_right (K L : Mat2) (c : ℝ) :
    colourPair K ((c : ℂ) • L) = c * colourPair K L := by
  simp only [colourPair, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_div_assoc]

theorem colourPair_smul_left (K L : Mat2) (c : ℝ) :
    colourPair ((c : ℂ) • K) L = c * colourPair K L := by
  rw [colourPair_symm, colourPair_smul_right, colourPair_symm]

theorem axis_alg (u : SeedPair) : IsSu2Alg (blochHiggs u) :=
  ⟨blochHiggs_hermitian u, blochHiggs_traceless u⟩

theorem axis_square (hu : normSq u = 1) : blochHiggs u * blochHiggs u = 1 := by
  rw [blochHiggs_sq, hu, Complex.ofReal_one, one_pow, one_smul]

theorem axis_self (hu : normSq u = 1) : axis u (blochHiggs u) = 1 := by
  rw [axis, colourPair, axis_square hu, Matrix.trace_fin_two]
  norm_num

theorem inFrame_trace (hu : normSq u = 1) (M : Mat2) :
    (inFrame u M).trace = M.trace := by
  rw [inFrame, Matrix.trace_mul_comm, ← Matrix.mul_assoc, (frame_su2 hu).2.1, Matrix.one_mul]

theorem inFrame_axis_right (hu : normSq u = 1) (M : Mat2) :
    inFrame u (M * blochHiggs u) = inFrame u M * diag₂ 1 (-1) := by
  simp only [inFrame, Matrix.mul_assoc, higgs_in_frame hu]

theorem inFrame_alg (hu : normSq u = 1) (hK : IsSu2Alg K) :
    IsSu2Alg (inFrame u K) := by
  refine ⟨?_, (inFrame_trace hu K).trans hK.2⟩
  rw [inFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hK.1, Matrix.mul_assoc]

/-- Obie wartości diagonalne dowolnego generatora mierzą dokładnie rzut
na oś Higgsa, również wobec macierzy z elementami pozadiagonalnymi. -/
theorem inFrame_diagonal (hu : normSq u = 1) (hK : IsSu2Alg K) :
    inFrame u K 0 0 = (axis u K : ℂ) ∧ inFrame u K 1 1 = -(axis u K : ℂ) := by
  let C := inFrame u K
  have hc : IsSu2Alg C := inFrame_alg hu hK
  have he : C 1 1 = - C 0 0 :=
    eq_neg_of_add_eq_zero_right (by simpa only [Matrix.trace_fin_two] using hc.2)
  have hs : star (C 0 0) = C 0 0 := congrFun (congrFun hc.1 0) 0
  have hi := congrArg Complex.im hs
  rw [Complex.star_def, Complex.conj_im] at hi
  have hr : axis u K = (C 0 0).re := by
    rw [axis, colourPair, ← inFrame_trace hu, inFrame_axis_right hu]
    change (C * diag₂ 1 (-1)).trace.re / 2 = _
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, diag₂, he]
  have hx : C 0 0 = (axis u K : ℂ) := by
    apply Complex.ext
    · exact hr.symm
    · rw [Complex.ofReal_im]
      linarith
  exact ⟨hx, he.trans (congrArg Neg.neg hx)⟩

/-- Rzeczywisty iloczyn w kierunku generatora. -/
def colourDensity (K : Mat2) (X : IsoSpinor) : ℝ :=
  (jrInner X (isoActSpinor K X)).re

/-- Różniczka części chiralnej w kierunku zmiany pola Higgsa. -/
def axialSource (K : Mat2) (X : IsoSpinor) : ℝ :=
  (jrInner X (isoActSpinor K (onSpin axial X))).re

theorem pure_inner (hu : normSq u = 1) (hK : IsSu2Alg K) (P D : DiracSpinor) :
    jrInner (mix u 0 P) (isoActSpinor K (mix u 0 D)) =
      -(axis u K : ℂ) * diracInner P D := by
  have move (X Y : IsoSpinor) :
      jrInner (isoActSpinor (frame u) X) Y = jrInner X (isoActSpinor (frame u)ᴴ Y) := by
    rw [jrInner_adj, Matrix.conjTranspose_conjTranspose]
  rw [mix_as_iso, mix_as_iso, move, ← actSpinor_mul, ← actSpinor_mul]
  change jrInner ![0,P] (isoActSpinor (inFrame u K) ![0,D]) = _
  simp only [jrInner, Fin.sum_univ_two, actSpinor_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_zero, zero_add, (inFrame_diagonal hu hK).2]
  have hz (Y : DiracSpinor) : diracInner 0 Y = 0 := by simp [diracInner, pairInner]
  rw [hz, zero_add]
  simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]

theorem pure_density (hu : normSq u = 1) (hK : IsSu2Alg K) (D : DiracSpinor) :
    colourDensity K (mix u 0 D) = -axis u K * diracDensity D := by
  simp [colourDensity, pure_inner hu hK, diracInner_self]

theorem pure_axial (hu : normSq u = 1) (hK : IsSu2Alg K) (D : DiracSpinor) :
    axialSource K (mix u 0 D) = -axis u K * (diracInner D (axial D)).re := by
  have h0 : axial 0 = 0 := by simp [axial]
  rw [axialSource, onSpin_mix axial_linear, h0, pure_inner hu hK]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero]

theorem pure_bond (hu : normSq u = 1) (hK : IsSu2Alg K) (r q : ℝ)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) (P D : DiracSpinor) :
    jrBond r a (K * embed u q A a x) (mix u 0 P) (mix u 0 D) =
      -(axis u K : ℂ) * diracInner P (star (gridLink q A a x) • hop r 1 a D) := by
  have hz : hop r 1 a 0 = 0 := by
    simpa only [zero_smul, add_zero] using hop_linear r 1 a 0 0 0 0
  rw [jrBond, onSpin_mix (hop_linear r 1 a), hz, actSpinor_mul,
    actSpinor_mix (forward_frame hu q A a x), smul_zero, pure_inner hu hK]

/-- Zmienna E może pozostać na osi z punktu widzenia prądu czystej linii.
Wniosek nie wykorzystuje małości amplitudy fermionu ani założenia o r. -/
theorem pure_current (hu : normSq u = 1) (hK : IsSu2Alg K) [∀ a, NeZero (n a)]
    (r q : ℝ) (A : LinkArray n) (D : DiracField n) (a : Fin 3) (x : Sites n) :
    jrCurrent K r (embed u q A) (join u 0 D) a x =
      axis u K * jrCurrent (blochHiggs u) r (embed u q A) (join u 0 D) a x := by
  simp only [jrCurrent_eval, join, Pi.zero_apply, pure_bond hu hK,
    pure_bond hu (axis_alg u), axis_self hu, Complex.ofReal_one, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

theorem ad_axis_back (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    (embed u q A a x)ᴴ * blochHiggs u * embed u q A a x = blochHiggs u := by
  rw [embed, hopf_adj hu]
  have h := hopfRot_stabilizes_blochHiggs (-(q * A a x)) (ne_zero_of_eq_one hu)
  rwa [hopf_adj hu, neg_neg] at h

theorem axis_transport (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (a : Fin 3) (x : Sites n) (K : Mat2) :
    axis u (embed u q A a x * K * (embed u q A a x)ᴴ) = axis u K := by
  rw [axis, colourPair, Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ad_axis_back hu]
  exact colourPair_symm _ _

end SeedCore.V5.B1Restrict
