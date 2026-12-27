import SeedCore.V5.YangMills.B1RestrictCoordinates
import SeedCore.V5.YangMills.B1RestrictWard
import SeedCore.V5.YangMills.B1RestrictPlus

/-!
# Pełne tło kolorowe i jego jednoznaczność

Rozdzielamy tło osiowe L5 od ogólnego zewnętrznego źródła w algebrze.
Pełna reszta Gaussa wyznacza takie źródło bez wyboru kierunku.
Na zgodnej trajektorii wartość wyznaczona w chwili zero jest stała.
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


open Regular (basis basis_alg pack pack_coordinates)

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ} {K : Mat2}

theorem matrix_real (c : ℝ) (M : Mat2) : c • M = (c : ℂ) • M := by
  ext i j : 2
  simp [Complex.real_smul]

theorem pack_explicit (w : Fin 3 → ℝ) :
    pack w = (w 0 : ℂ) • basis 0 + (w 1 : ℂ) • basis 1 + (w 2 : ℂ) • basis 2 := by
  simp only [← matrix_real]
  rfl

theorem pack_alg (w : Fin 3 → ℝ) : IsSu2Alg (pack w) := by
  have h (i) := basis_alg i
  rw [pack_explicit]
  constructor
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (h _).1,
      Complex.star_def, Complex.conj_ofReal]
  · simp only [Matrix.trace_add, Matrix.trace_smul, (h _).2, smul_zero, add_zero]

theorem pair_pack (K : Mat2) (w : Fin 3 → ℝ) :
    colourPair K (pack w) = w 0 * colourPair (basis 0) K +
      w 1 * colourPair (basis 1) K + w 2 * colourPair (basis 2) K := by
  have hadd (L M : Mat2) : colourPair (L + M) K = colourPair L K + colourPair M K := by
    rw [colourPair, Matrix.add_mul, Matrix.trace_add, Complex.add_re, add_div]
    rfl
  rw [colourPair_symm,pack_explicit,hadd,hadd,colourPair_smul_left,
    colourPair_smul_left,colourPair_smul_left]

theorem density_pack (w : Fin 3 → ℝ) (Y : IsoSpinor) :
    colourDensity (pack w) Y = w 0 * colourDensity (basis 0) Y +
      w 1 * colourDensity (basis 1) Y + w 2 * colourDensity (basis 2) Y := by
  simp only [pack_explicit,colourDensity,actSpinor_add,actSpinor_smul,jrInner_add,jrInner_smul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def densityMatrix (Y : IsoSpinor) : Mat2 := pack (fun i => colourDensity (basis i) Y)

theorem density_pair (hK : IsSu2Alg K) (Y : IsoSpinor) :
    colourPair K (densityMatrix Y) = colourDensity K Y := by
  have hh := density_pack (fun i => colourPair (basis i) K) Y
  rw [pack_coordinates hK] at hh
  rw [densityMatrix,pair_pack,hh]
  ring

variable [∀ a, NeZero (n a)] {B C : Sites n → Mat2}
  {U F : NonAbelianLinks n 2} {H P : Sites n → Mat2} {Y : DoubletField n}

theorem colour_background_unique (hq : q ≠ 0) (hB : AlgSites B) (hC : AlgSites C)
    (hb : gaussLaw q B U F H P Y) (hc : gaussLaw q C U F H P Y) : B = C := by
  funext x
  have hh (i : Fin 3) : colourPair (basis i) (B x) = colourPair (basis i) (C x) := by
    apply mul_left_cancel₀ hq
    linarith [hb x (basis i) (basis_alg i),hc x (basis i) (basis_alg i)]
  exact (pack_coordinates (hB x)).symm.trans
    ((congrArg pack (funext hh)).trans (pack_coordinates (hC x)))

def requiredBackground (u : SeedPair) (q : ℝ) (Y : DoubletField n) (E : LinkArray n) :
    Sites n → Mat2 :=
  fun x => -densityMatrix (Y x) - ((divergence E x / q : ℝ) : ℂ) • blochHiggs u

theorem required_alg (u : SeedPair) (q : ℝ) (Y : DoubletField n) (E : LinkArray n) :
    AlgSites (requiredBackground u q Y E) := by
  intro x
  have hy : IsSu2Alg (densityMatrix (Y x)) := pack_alg _
  constructor
  · simp only [requiredBackground,Matrix.conjTranspose_sub,Matrix.conjTranspose_neg,
      Matrix.conjTranspose_smul,hy.1,blochHiggs_hermitian,Complex.star_def,Complex.conj_ofReal]
  · simp only [requiredBackground,Matrix.trace_sub,Matrix.trace_neg,Matrix.trace_smul,
      hy.2,blochHiggs_traceless,smul_zero,neg_zero,sub_zero]

theorem required_gauss (hu : normSq u = 1) (hq : q ≠ 0)
    (Y : DoubletField n) (A E : LinkArray n) :
    gaussLaw q (requiredBackground u q Y E) (embed u q A) (axisLinks u E)
      (constantHiggs u) 0 Y := by
  intro x K hK
  have hh : colourPair K (requiredBackground u q Y E x) =
      -colourDensity K (Y x) - divergence E x / q * axis u K := by
    rw [requiredBackground,← density_pair hK,axis]
    have he (L M : Mat2) : colourPair K (-L - M) = -colourPair K L - colourPair K M := by
      simp only [colourPair,Matrix.mul_sub,Matrix.mul_neg,Matrix.trace_sub,Matrix.trace_neg,
        Complex.sub_re,Complex.neg_re,sub_div,neg_div]
    rw [he,colourPair_smul_right]
  rw [colourDivergence_axis hu,hh,Pi.zero_apply,colourPair_zero_left,mul_zero,sub_zero]
  field_simp
  ring

theorem colour_background_iff (hu : normSq u = 1) (hq : q ≠ 0) (hB : AlgSites B)
    (Y : DoubletField n) (A E : LinkArray n) :
    gaussLaw q B (embed u q A) (axisLinks u E) (constantHiggs u) 0 Y ↔
      B = requiredBackground u q Y E := by
  have hh := required_gauss hu hq Y A E
  exact ⟨fun h => colour_background_unique hq hB (required_alg _ _ _ _) h hh,fun he => he.symm ▸ hh⟩

theorem pure_background (hu : normSq u = 1) (hq : q ≠ 0) (D : DiracField n)
    (E : LinkArray n) :
    requiredBackground u q (join u 0 D) E =
      axisSite u (fun x => diracDensity (D x) - divergence E x / q) := by
  symm
  apply (colour_background_iff hu hq (axisSite_alg u _) _ 0 _).mp
  apply (gauss_pure_iff hu hq _ _ _ _).mpr
  funext x
  simp only [gaussDW,sub_sub_cancel,mul_div_cancel₀ _ hq,sub_self,Pi.zero_apply]

theorem fixed_colour_background (hu : normSq u = 1) (hq : q ≠ 0)
    {m r gY lam v : ℝ} {Ψ : ℝ → DoubletField n} {A E Z : ℝ → LinkArray n}
    (hd : jrEvolution m r gY (fun t => embed u q (A t)) (fun _ _ => blochHiggs u) Ψ)
    (hj : ∀ t, currentAligned u r (embed u q (A t)) (Ψ t))
    (hs : ∀ t, scalarBalanced u lam v gY (Ψ t))
    (hz : ∀ t x, divergence (Z t) x = 0)
    (he : ∀ t a x, HasDerivAt (fun s => E s a x)
      (Z t a x - jrChargeCurrent u r q (embed u q (A t)) (Ψ t) a x) t) :
    ∃! B, AlgSites B ∧ ∀ t, gaussLaw q B (embed u q (A t)) (axisLinks u (E t))
      (constantHiggs u) 0 (Ψ t) := by
  let T := requiredBackground u q (Ψ 0) (E 0)
  have ht := required_gauss hu hq (Ψ 0) (A 0) (E 0)
  refine ⟨T,⟨required_alg _ _ _ _,?_⟩,?_⟩
  · intro t x K hK
    have hh := constraint_residual_constant hu hK hd hj hs hz he 0 t 0 x
    have hg := ht x K hK
    simp only [Pi.zero_apply,colourPair_zero_left,mul_zero,sub_zero,T] at hg ⊢
    linarith
  · rintro B ⟨hB,h⟩
    exact colour_background_unique hq hB (required_alg _ _ _ _) (h 0) ht

end SeedCore.V5.B1Restrict
