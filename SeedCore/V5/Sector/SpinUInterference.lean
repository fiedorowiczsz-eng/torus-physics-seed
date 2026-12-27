import SeedCore.V5.Sector.SpinUAligned
import SeedCore.V5.Sector.SpinUScalar
import SeedCore.V5.Sector.SpinUWave

/-!
# Kiedy znikają obie składowe poprzeczne źródła?

Ortogonalność czteroskładnikowych spinorów Diraca nie wyklucza
interferencji ich dwóch niezerowych par Weyla. Odpowiedź zależy od
jednej sumy zespolonej. Kryterium jej zerowania jest wspólne dla obu mas.
-/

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
open SeedCore.V5.Product
namespace SeedCore.V5.SpinU

/-- Iloczyn dwóch dozwolonych par Weyla w punkcie stałym. -/
def overlap (X : IsoSpinor) : ℂ := pairInner (X 0).1 (X 1).2

def massPhase : Mode → ℂ
  | .chiral => -Complex.I
  | .scalar => 1

theorem massPhase_ne (b : Mode) : massPhase b ≠ 0 := by
  cases b <;> simp [massPhase]

theorem Split.source {X : IsoSpinor} (h : Split X) (b : Mode) (y : ℝ) (K : Color) :
    sourceY b y X K = 2 * y * (K.val 0 1 * massPhase b * overlap X).re := by
  have hk : star (K.val 0 1) = K.val 1 0 :=
    congrArg (fun M : Mat2 => M 1 0) (herm K)
  have hl (v : SeedPair) : pairInner 0 v = 0 := by simp [pairInner]
  have hn (u v : SeedPair) : pairInner u (-v) = -pairInner u v := by
    simp only [pairInner, Prod.fst_neg, Prod.snd_neg, mul_neg]
    ring
  have hi : star Complex.I = -Complex.I := by simp
  have he : jrInner X (isoActSpinor K.val (onSpin (massOp b) X)) =
      K.val 0 1 * massPhase b * overlap X + star (K.val 0 1 * massPhase b * overlap X) := by
    cases b <;> simp [jrInner, Fin.sum_univ_two, actSpinor_apply, onSpin, massOp, axial,
      betaSpin, diracInner, pairInner_smul_right, hl, hn, h.1, h.2,
      overlap, massPhase, star_mul', hk, hi, pairInner_conj]
    ring
  rw [sourceY, he, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- K₀₁ = u jest dowolną liczbą zespoloną. -/
def offAxis (u : ℂ) : Color :=
  ⟨!![0, u; star u, 0],
    by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
    by simp [Matrix.trace_fin_two]⟩

theorem test_offAxis {b : Mode} {a : ℂ} :
    (∀ K : Color, 2 * (K.val 0 1 * massPhase b * a).re = 0) ↔ a = 0 := by
  constructor
  · intro h
    have hz : massPhase b * a = 0 := by
      apply Complex.ext
      · have he := h (offAxis 1)
        change 2 * (1 * massPhase b * a).re = 0 at he
        rw [one_mul] at he
        rw [Complex.zero_re]
        linarith
      · have he := h (offAxis Complex.I)
        change 2 * (Complex.I * massPhase b * a).re = 0 at he
        rw [mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul] at he
        rw [Complex.zero_im]
        linarith
    exact (mul_eq_zero.mp hz).resolve_left (massPhase_ne b)
  · intro h K
    rw [h, mul_zero, Complex.zero_re, mul_zero]

variable {ι : Type} [Fintype ι]

def interference (d : Model ι) (X : ι → IsoSpinor) : ℂ :=
  ∑ i, (d.y i : ℂ) * overlap (X i)

/-- Ujemne orientacje mogą znosić wkłady różnych smaków. -/
theorem source_sum (d : Model ι) {X : ι → IsoSpinor} (h : ∀ i, Split (X i)) (K : Color) :
    (∑ i, sourceY d.mode (d.y i) (X i) K) =
      2 * (K.val 0 1 * massPhase d.mode * interference d X).re := by
  rw [interference, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).source, show K.val 0 1 * massPhase d.mode * (↑(d.y i) * overlap (X i)) =
    ↑(d.y i) * (K.val 0 1 * massPhase d.mode * overlap (X i)) by ring]
  rw [Complex.mul_re (d.y i : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_assoc]

theorem source_zero_iff (d : Model ι) {X : ι → IsoSpinor} (h : ∀ i, Split (X i)) :
    (∀ K : Color, (∑ i, sourceY d.mode (d.y i) (X i) K) = 0) ↔ interference d X = 0 := by
  simp only [source_sum d h]
  exact test_offAxis

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {s : World n ι}

/-- Równanie w dowolnym kierunku K dla początkowej konfiguracji biegunowej. -/
theorem pole_force_pair (d : Model ι) (hv : valid s) (hs : Sector s)
    (hφ : s.1.1.2 = fun _ => fromSeed pole) (x : Sites n) (K : Color) :
    trPair ((forceU d s.1).2 x).val K.val = -restoring d.c 1 * trPair Z K.val -
      d.weight * ∑ i, sourceY d.mode (d.y i) (s.1.2.2 i x) K := by
  have hd (a : Fin 3) (y : Sites n) : covariantDiff s.1.1.1 s.1.1.2 a y = 0 := by
    rw [covariantDiff, hφ]
    change s.1.1.1 a y * Z * (s.1.1.1 a y)ᴴ - Z = 0
    rw [hs.links, Matrix.mul_assoc, (hv a y).2.1, Matrix.mul_one, sub_self]
  have hl : adjointLaplacian s.1.1.1 s.1.1.2 x = 0 := by simp [adjointLaplacian, hd]
  have hz : trPair 0 K.val = 0 := by simp [trPair]
  have hu : trPair Z Z = 1 := coord_pole
  have he : (fromSeed pole).val = Z := rfl
  rw [scalar_force_pair, phiRHS, hl, hz, hφ, he, hu, restoring, one_pow, mul_one, zero_sub,
    neg_mul]

/-- Kryterium osiowości pełnej siły, niezależne od λ i v. W szczególności
rozróżnia brak siły poprzecznej od zerowania tylko jej jednej współrzędnej. -/
theorem pole_force_along_iff (d : Model ι) (hv : valid s) (hs : Sector s)
    (hφ : s.1.1.2 = fun _ => fromSeed pole) (x : Sites n) :
    Along ((forceU d s.1).2 x) ↔ interference d (fun i => s.1.2.2 i x) = 0 := by
  rw [← source_zero_iff d (fun i => hs.spin i x)]
  constructor
  · intro h K
    have he (i : ι) := (hs.spin i x).radial_source d.mode (d.y i)
    have hc : coord ((forceU d s.1).2 x) = -restoring d.c 1 := by
      change trPair _ (fromSeed pole).val = _
      rw [pole_force_pair d hv hs hφ, show trPair Z (fromSeed pole).val = 1 from coord_pole]
      simp only [he, Finset.sum_const_zero, mul_zero, sub_zero, mul_one]
    have hh := pole_force_pair d hv hs hφ x K
    rw [h.reconstruct, hc, Submodule.coe_smul, trPair_smul_left] at hh
    have hz : (fromSeed pole).val = Z := rfl
    rw [hz] at hh
    exact (mul_eq_zero.mp (sub_eq_self.mp hh.symm)).resolve_left d.positive.ne'
  · intro h
    refine ⟨-restoring d.c 1, color_ext fun K => ?_⟩
    rw [pole_force_pair d hv hs hφ, h K, mul_zero, sub_zero, Submodule.coe_smul,
      trPair_smul_left]
    rfl

end SeedCore.V5.SpinU
