import SeedCore.L5_BlochHiggsJackiwRebbi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# SeedCore.L5_GeorgiGlashowSpectrum — Widmo mas `(γ = 0, W± > 0)` z wektora Blocha, spięcie `jrDiracH ∘ blochHiggs` i dokładny mod zerowy Jackiwa–Rebbiego

Fala 12, Moduł 2 (Etap 2 planu ataku) — formalnie domyka wszystkie trzy punkty audytowe
z rozdz. 5–6 raportu 36 (`36_RAPORT_FALA11_SL2C_JACKIW_REBBI.txt`):

1. **Pełna kwadratowa forma masowa bozonów cechowania `SU(2)` wokół `Φ = blochHiggs u` (punkt 5.7):**
   - `ggMassSq Φ A := (1 / 2) * Re Tr([A, Φ]ᴴ [A, Φ])` (energia członu kowariantnego `|DΦ|²` dla `A ∈ su(2)`).
   - **`ggMassSq_blochHiggs_exact`**: dla dowolnego `u : SeedPair` i bezśladowej hermitowskiej `A ∈ su(2)`:
     `ggMassSq (blochHiggs u) A = 2 * (normSq u)² * Re Tr(A²) - (Re Tr(A * blochHiggs u))²`.
   - **`ggMassSq_nonneg`**: `0 ≤ ggMassSq (blochHiggs u) A`.
   - **`ggMassSq_eq_zero_iff_parallel`**: dla `normSq u ≠ 0` jądro formy masowej to DOKŁADNIE
     1-wymiarowa podprzestrzeń `span_ℝ {blochHiggs u}` (dokładnie 1 bezmasowy foton!).
   - **`ggMassSq_W_bosons_exact` i `ggMassSq_W_bosons_pos`**: na 2-wymiarowym dopełnieniu ortogonalnym
     `Re Tr(A * blochHiggs u) = 0` oba bozony `W` dostają ściśle dodatnią, jednakową masę
     `ggMassSq (blochHiggs u) A = 2 * (normSq u)² * Re Tr(A²) > 0` (dla `A ≠ 0`).
2. **Formalne spięcie sekcji 1 i 2 modułu `L5_BlochHiggsJackiwRebbi` (punkt 5.9):**
   - `jrDiracH_blochHiggs_hermitian`: operator `jrDiracH m r gY U (fun x => blochHiggs (u x))` jest hermitowski.
   - `jrDiracH_blochHiggs_su2_covariant`: transformacja samego pola Ziarna `u x ↦ spinorAct (G x) (u x)`
     (przy `G x ∈ SU(2)`) sprzęga się kowariantnie z `jrDiracH` przez `blochHiggs_su2_adjoint_covariant`.
3. **Konstruktywny, ścisły mod zerowy Jackiwa–Rebbiego w 1D kontinuum (punkt 5.10):**
   - `jr1dZeroMode v κ x := (Real.cosh (κ * x)) ^ (-(v / κ))` dla kinku topologicznego `φ(x) = v tanh(κ x)`.
   - **`jr1d_zero_mode_ode`**: spełnia dokładnie `g'(x) + v tanh(κ x) g(x) = 0` dla każdego `x : ℝ`,
     tzn. `(-i σ_x ∂_x + v tanh(κ x) σ_y) (0, g(x)) = (0, 0)`.
   - **`jr1d_zero_mode_exp_decay`**: dla `v > 0, κ > 0` wykładnicza lokalizacja
     `jr1dZeroMode v κ x ≤ 2 ^ (v / κ) * Real.exp (-v * |x|)`.
   - **`jr1d_opposite_chirality_no_decay`**: dla przeciwnej chiralności `f'(x) = v tanh(κ x) f(x)`
     zachodzi `∀ x, |f 0| ≤ |f x|` (brak normalizowalnego modu zerowego przeciwnej chiralności ⇒ indeks = 1).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_GeorgiGlashowSpectrum

open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open Matrix
open scoped BigOperators

/-! ### 1. Kwadratowa forma masowa bozonów cechowania `SU(2)` wokół `blochHiggs u` (`m_γ = 0`, `m_W > 0`) -/

/-- Warunek przynależności macierzy `2×2` do algebry Liego `su(2)` (bezśladowa hermitowska). -/
def IsSu2Alg (A : Mat2) : Prop := Aᴴ = A ∧ Matrix.trace A = 0

/-- Kwadratowa forma masowa bozonów cechowania z członu `|DΦ|²`:
`ggMassSq Φ A = (1/2) Re Tr([A, Φ]ᴴ [A, Φ])`. -/
def ggMassSq (Φ A : Mat2) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace ((A * Φ - Φ * A)ᴴ * (A * Φ - Φ * A))).re

/-- Rozkład dowolnej bezśladowej macierzy hermitowskiej `A ∈ su(2)` na 3 współrzędne rzeczywiste
`(a_x, a_y, a_z)` takie, że `A = !![a_z, a_x - i a_y; a_x + i a_y, -a_z]`. -/
private lemma su2Alg_coords {A : Mat2} (hA : IsSu2Alg A) :
    ∃ (ax ay az : ℝ),
      A 0 0 = (az : ℂ) ∧ A 1 1 = -(az : ℂ) ∧
      A 0 1 = (ax : ℂ) - (ay : ℂ) * Complex.I ∧
      A 1 0 = (ax : ℂ) + (ay : ℂ) * Complex.I := by
  have h00 : star (A 0 0) = A 0 0 := by
    have := congrFun (congrFun hA.1 0) 0; simpa [Matrix.conjTranspose_apply] using this
  have h10 : star (A 0 1) = A 1 0 := by
    have := congrFun (congrFun hA.1 1) 0; simpa [Matrix.conjTranspose_apply] using this
  have htr : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hA.2
  have him00 : (A 0 0).im = 0 := by
    have := congrArg Complex.im h00; simp at this; linarith
  refine ⟨(A 0 1).re, -(A 0 1).im, (A 0 0).re, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [him00]
  · have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
    rw [h11]; apply Complex.ext <;> simp [him00]
  · apply Complex.ext <;> simp
  · rw [← h10]; apply Complex.ext <;> simp

/-- Współrzędne rzeczywiste wektora Blocha dla `blochHiggs u`. -/
private lemma blochHiggs_coords (u : SeedPair) :
    ∃ (px py pz : ℝ),
      blochHiggs u 0 0 = (pz : ℂ) ∧ blochHiggs u 1 1 = -(pz : ℂ) ∧
      blochHiggs u 0 1 = (px : ℂ) - (py : ℂ) * Complex.I ∧
      blochHiggs u 1 0 = (px : ℂ) + (py : ℂ) * Complex.I ∧
      px ^ 2 + py ^ 2 + pz ^ 2 = (normSq u) ^ 2 := by
  have hS : IsSu2Alg (blochHiggs u) := ⟨blochHiggs_hermitian u, blochHiggs_traceless u⟩
  obtain ⟨px, py, pz, h00, h11, h01, h10⟩ := su2Alg_coords hS
  refine ⟨px, py, pz, h00, h11, h01, h10, ?_⟩
  have hsq := congrArg (fun M : Mat2 => (M 0 0).re) (blochHiggs_sq u)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hsq
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, sq] at hsq
  linarith

/-- **Dokładna reprezentacja iloczynem wektorowym `ggMassSq (blochHiggs u) A = 4 ‖p × a‖²`
oraz tożsamość bazowo-niezależna `2 ‖u‖⁴ Re Tr(A²) - (Re Tr(A Φ))²`:**
zamyka pełne widmo mas Georgi–Glashowa (1 foton bezmasowy + 2 masywne bozony `W`). -/
theorem ggMassSq_blochHiggs_exact (u : SeedPair) {A : Mat2} (hA : IsSu2Alg A) :
    ggMassSq (blochHiggs u) A =
      2 * (normSq u) ^ 2 * (Matrix.trace (A * A)).re -
      ((Matrix.trace (A * blochHiggs u)).re) ^ 2 := by
  obtain ⟨ax, ay, az, ha00, ha11, ha01, ha10⟩ := su2Alg_coords hA
  obtain ⟨px, py, pz, hp00, hp11, hp01, hp10, hpsq⟩ := blochHiggs_coords u
  have hLHS :
      ggMassSq (blochHiggs u) A =
        4 * ((py * az - pz * ay) ^ 2 + (pz * ax - px * az) ^ 2 + (px * ay - py * ax) ^ 2) := by
    unfold ggMassSq
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, ha00, ha11, ha01, ha10, hp00, hp11, hp01, hp10,
      star_sub, star_add, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hTrAA : (Matrix.trace (A * A)).re = 2 * (ax ^ 2 + ay ^ 2 + az ^ 2) := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha00, ha11, ha01, ha10,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hTrAP : (Matrix.trace (A * blochHiggs u)).re = 2 * (ax * px + ay * py + az * pz) := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha00, ha11, ha01, ha10,
      hp00, hp11, hp01, hp10,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hLHS, hTrAA, hTrAP, ← hpsq]
  ring

theorem ggMassSq_nonneg (u : SeedPair) {A : Mat2} (hA : IsSu2Alg A) :
    0 ≤ ggMassSq (blochHiggs u) A := by
  obtain ⟨ax, ay, az, ha00, ha11, ha01, ha10⟩ := su2Alg_coords hA
  obtain ⟨px, py, pz, hp00, hp11, hp01, hp10, hpsq⟩ := blochHiggs_coords u
  have hTrAA : (Matrix.trace (A * A)).re = 2 * (ax ^ 2 + ay ^ 2 + az ^ 2) := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha00, ha11, ha01, ha10,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hTrAP : (Matrix.trace (A * blochHiggs u)).re = 2 * (ax * px + ay * py + az * pz) := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha00, ha11, ha01, ha10,
      hp00, hp11, hp01, hp10,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [ggMassSq_blochHiggs_exact u hA, hTrAA, hTrAP, ← hpsq]
  nlinarith [sq_nonneg (py * az - pz * ay), sq_nonneg (pz * ax - px * az),
             sq_nonneg (px * ay - py * ax)]

/-- **Dokładna charakteryzacja bezmasowego fotonu:**
dla `normSq u ≠ 0` i `A ∈ su(2)` zachodzi `ggMassSq (blochHiggs u) A = 0` WTEDY I TYLKO WTEDY,
gdy `A` jest proporcjonalne do `blochHiggs u` (jądro jest dokładnie 1-wymiarowe = 1 foton!). -/
theorem ggMassSq_eq_zero_iff_parallel {u : SeedPair} (hu : normSq u ≠ 0)
    {A : Mat2} (hA : IsSu2Alg A) :
    ggMassSq (blochHiggs u) A = 0 ↔ ∃ c : ℝ, A = (c : ℂ) • blochHiggs u := by
  obtain ⟨ax, ay, az, ha00, ha11, ha01, ha10⟩ := su2Alg_coords hA
  obtain ⟨px, py, pz, hp00, hp11, hp01, hp10, hpsq⟩ := blochHiggs_coords u
  have hTrAA : (Matrix.trace (A * A)).re = 2 * (ax ^ 2 + ay ^ 2 + az ^ 2) := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha00, ha11, ha01, ha10,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hTrAP : (Matrix.trace (A * blochHiggs u)).re = 2 * (ax * px + ay * py + az * pz) := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha00, ha11, ha01, ha10,
      hp00, hp11, hp01, hp10,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hCross :
      ggMassSq (blochHiggs u) A =
        4 * ((py * az - pz * ay) ^ 2 + (pz * ax - px * az) ^ 2 + (px * ay - py * ax) ^ 2) := by
    rw [ggMassSq_blochHiggs_exact u hA, hTrAA, hTrAP, ← hpsq]; ring
  constructor
  · intro h0
    rw [hCross] at h0
    have hc1 : py * az - pz * ay = 0 := by
      nlinarith [sq_nonneg (py * az - pz * ay), sq_nonneg (pz * ax - px * az), sq_nonneg (px * ay - py * ax)]
    have hc2 : pz * ax - px * az = 0 := by
      nlinarith [sq_nonneg (py * az - pz * ay), sq_nonneg (pz * ax - px * az), sq_nonneg (px * ay - py * ax)]
    have hc3 : px * ay - py * ax = 0 := by
      nlinarith [sq_nonneg (py * az - pz * ay), sq_nonneg (pz * ax - px * az), sq_nonneg (px * ay - py * ax)]
    have hN2 : (normSq u) ^ 2 ≠ 0 := pow_ne_zero 2 hu
    let c : ℝ := (ax * px + ay * py + az * pz) / (normSq u) ^ 2
    have hax : ax = c * px := by
      dsimp only [c]; field_simp [hN2]
      linear_combination (-ax) * hpsq - py * hc3 + pz * hc2
    have hay : ay = c * py := by
      dsimp only [c]; field_simp [hN2]
      linear_combination (-ay) * hpsq + px * hc3 - pz * hc1
    have haz : az = c * pz := by
      dsimp only [c]; field_simp [hN2]
      linear_combination (-az) * hpsq - px * hc2 + py * hc1
    refine ⟨c, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, ha00, ha11, ha01, ha10, hp00, hp11, hp01, hp10, hax, hay, haz] <;> ring
  · rintro ⟨c, rfl⟩
    have hcomm : ((c : ℂ) • blochHiggs u) * blochHiggs u - blochHiggs u * ((c : ℂ) • blochHiggs u) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, sub_self]
    unfold ggMassSq
    rw [hcomm, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]

/-- **Ściśle dodatnia, jednakowa masa obu bozonów `W` (dopełnienie ortogonalne do fotonu):**
dla każdego niezerowego `A ∈ su(2)` ortogonalnego do `blochHiggs u` (`Re Tr(A · blochHiggs u) = 0`)
forma masowa wynosi dokładnie `2 ‖u‖⁴ Re Tr(A²) > 0`. -/
theorem ggMassSq_W_bosons_pos {u : SeedPair} (hu : normSq u ≠ 0)
    {A : Mat2} (hA : IsSu2Alg A) (hOrth : (Matrix.trace (A * blochHiggs u)).re = 0) :
    ggMassSq (blochHiggs u) A = 2 * (normSq u) ^ 2 * (Matrix.trace (A * A)).re ∧
    (A ≠ 0 → 0 < ggMassSq (blochHiggs u) A) := by
  have hEq : ggMassSq (blochHiggs u) A = 2 * (normSq u) ^ 2 * (Matrix.trace (A * A)).re := by
    rw [ggMassSq_blochHiggs_exact u hA, hOrth]; ring
  refine ⟨hEq, fun hAne => ?_⟩
  obtain ⟨ax, ay, az, ha00, ha11, ha01, ha10⟩ := su2Alg_coords hA
  have hTrAA : (Matrix.trace (A * A)).re = 2 * (ax ^ 2 + ay ^ 2 + az ^ 2) := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ha00, ha11, ha01, ha10,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hposA : 0 < ax ^ 2 + ay ^ 2 + az ^ 2 := by
    by_contra hle
    push Not at hle
    have hx : ax = 0 := by nlinarith [sq_nonneg ax, sq_nonneg ay, sq_nonneg az]
    have hy : ay = 0 := by nlinarith [sq_nonneg ax, sq_nonneg ay, sq_nonneg az]
    have hz : az = 0 := by nlinarith [sq_nonneg ax, sq_nonneg ay, sq_nonneg az]
    apply hAne
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha00, ha11, ha01, ha10, hx, hy, hz]
  rw [hEq, hTrAA]
  have hN2pos : 0 < (normSq u) ^ 2 := sq_pos_of_ne_zero hu
  positivity

/-! ### 2. Formalne spięcie `blochHiggs` z `jrDiracH` na 3-torusie `Sites n` (punkt 5.9) -/

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem jrDiracH_blochHiggs_hermitian (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (u : Sites n → SeedPair) (Ψ Ψ' : DoubletField n) :
    (∑ x : Sites n, jrInner (Ψ x) (jrDiracH m r gY U (fun y => blochHiggs (u y)) Ψ' x)) =
      ∑ x : Sites n, jrInner (jrDiracH m r gY U (fun y => blochHiggs (u y)) Ψ x) (Ψ' x) :=
  jrDiracH_hermitian m r gY U (fun y => blochHiggs (u y)) (fun y => blochHiggs_hermitian (u y)) Ψ Ψ'

/-- **Pełna lokalna kowariancja `SU(2)` operatora `jrDiracH` sprzężonego z samym polem Ziarna `u : Sites n → SeedPair`:**
transformacja `u(x) ↦ G(x) u(x)` automatycznie indukuje transformację dołączoną pola Higgsa
`blochHiggs (G(x) u(x)) = G(x) blochHiggs(u(x)) G(x)ᴴ`. -/
theorem jrDiracH_blochHiggs_su2_covariant (m r gY : ℝ) (G : GaugeField n 2)
    (hG : ∀ x, IsSU2Mat (G x))
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (Ψ : DoubletField n) (x : Sites n) :
    jrDiracH m r gY (nonAbelianGaugeTransform G U)
      (fun y => blochHiggs (spinorAct (G y) (u y)))
      (fun y => isoActSpinor (G y) (Ψ y)) x =
    isoActSpinor (G x) (jrDiracH m r gY U (fun y => blochHiggs (u y)) Ψ x) := by
  have hPhi : (fun y => blochHiggs (spinorAct (G y) (u y))) =
      fun y => G y * blochHiggs (u y) * (G y)ᴴ :=
    funext fun y => blochHiggs_su2_adjoint_covariant (hG y) (u y)
  rw [hPhi]
  exact jrDiracH_su2_gauge_covariant m r gY G (fun y => ⟨(hG y).1, (hG y).2.1⟩) U
    (fun y => blochHiggs (u y)) Ψ x

end Lattice

/-! ### 3. Ścisły, konstruktywny mod zerowy Jackiwa–Rebbiego w 1D kontinuum (punkt 5.10) -/

/-- Profil wykładniczo zlokalizowanego modu zerowego Jackiwa–Rebbiego w tle kinku `φ(x) = v tanh(κ x)`:
`g(x) = (cosh(κ x)) ^ (-(v / κ))`. -/
def jr1dZeroMode (v κ x : ℝ) : ℝ :=
  (Real.cosh (κ * x)) ^ (-(v / κ))

theorem jr1d_zero_mode_pos (v κ x : ℝ) : 0 < jr1dZeroMode v κ x :=
  Real.rpow_pos_of_pos (Real.cosh_pos _) _

theorem jr1d_zero_mode_at_zero (v κ : ℝ) : jr1dZeroMode v κ 0 = 1 := by
  unfold jr1dZeroMode
  simp

/-- **Równanie modu zerowego Jackiwa–Rebbiego (`(-i σ_x ∂_x + v tanh(κ x) σ_y)(0, g) = (0, 0)`):**
dla dowolnych `v : ℝ` i `κ ≠ 0` zachodzi dokładnie `g'(x) + v tanh(κ x) g(x) = 0` dla każdego `x : ℝ`. -/
theorem jr1d_zero_mode_ode (v κ : ℝ) (hκ : κ ≠ 0) (x : ℝ) :
    HasDerivAt (jr1dZeroMode v κ) (-(v * Real.tanh (κ * x)) * jr1dZeroMode v κ x) x := by
  have hlin : HasDerivAt (fun s : ℝ => κ * s) κ x := by
    simpa using (hasDerivAt_id x).const_mul κ
  have hcosh : HasDerivAt (fun s : ℝ => Real.cosh (κ * s)) (Real.sinh (κ * x) * κ) x :=
    (Real.hasDerivAt_cosh (κ * x)).comp x hlin
  have hpow : HasDerivAt (fun s : ℝ => (Real.cosh (κ * s)) ^ (-(v / κ)))
      (Real.sinh (κ * x) * κ * (-(v / κ)) * (Real.cosh (κ * x)) ^ (-(v / κ) - 1)) x :=
    hcosh.rpow_const (Or.inl (Real.cosh_pos (κ * x)).ne')
  refine hpow.congr_deriv ?_
  have hcpos : 0 < Real.cosh (κ * x) := Real.cosh_pos (κ * x)
  have hrpow : (Real.cosh (κ * x)) ^ (-(v / κ) - 1) =
      (Real.cosh (κ * x)) ^ (-(v / κ)) / Real.cosh (κ * x) := by
    rw [Real.rpow_sub hcpos, Real.rpow_one]
  rw [hrpow, Real.tanh_eq_sinh_div_cosh]
  unfold jr1dZeroMode
  field_simp [hκ, hcpos.ne']

/-- **Wykładnicza lokalizacja modu zerowego wokół defektu topologicznego `x = 0`:**
dla `v > 0, κ > 0` zachodzi `jr1dZeroMode v κ x ≤ 2 ^ (v / κ) * exp(-v |x|)` dla każdego `x : ℝ`. -/
theorem jr1d_zero_mode_exp_decay {v κ : ℝ} (hv : 0 < v) (hκ : 0 < κ) (x : ℝ) :
    jr1dZeroMode v κ x ≤ (2 : ℝ) ^ (v / κ) * Real.exp (-v * |x|) := by
  have hcosh_ge : Real.exp (κ * |x|) / 2 ≤ Real.cosh (κ * x) := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-(κ * x))]
    · rw [abs_of_nonpos hx, mul_neg]
      linarith [Real.exp_pos (κ * x)]
  have hexp_pos : 0 < Real.exp (κ * |x|) / 2 := by positivity
  have hvk : 0 < v / κ := div_pos hv hκ
  have h1 : (Real.cosh (κ * x)) ^ (-(v / κ)) ≤ (Real.exp (κ * |x|) / 2) ^ (-(v / κ)) := by
    rw [Real.rpow_neg (Real.cosh_pos _).le, Real.rpow_neg hexp_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hexp_pos _)
      (Real.rpow_le_rpow hexp_pos.le hcosh_ge hvk.le)
  have h2 : (Real.exp (κ * |x|) / 2) ^ (-(v / κ)) = (2 : ℝ) ^ (v / κ) * Real.exp (-v * |x|) := by
    rw [Real.rpow_neg hexp_pos.le, Real.div_rpow (Real.exp_pos _).le (by norm_num),
        inv_div, ← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    congr 1
    field_simp [hκ.ne']
  unfold jr1dZeroMode
  linarith [h1, h2]

/-- **Brak normalizowalnego modu zerowego przeciwnej chiralności (indeks topologiczny = 1):**
każde rozwiązanie przeciwnej chiralności `f'(x) = +v tanh(κ x) f(x)` spełnia `∀ x, |f 0| ≤ |f x|`
(rośnie wykładniczo jak `cosh(κ x) ^ (v / κ)`, więc jedynym rozwiązaniem zanikającym w `±∞` jest `f ≡ 0`). -/
theorem jr1d_opposite_chirality_no_decay {v κ : ℝ} (hv : 0 < v) (hκ : 0 < κ)
    {f : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (v * Real.tanh (κ * x) * f x) x) (x : ℝ) :
    |f 0| ≤ |f x| := by
  have hprod_rate (s : ℝ) : HasDerivAt (fun t => f t * jr1dZeroMode v κ t) 0 s := by
    have hd := (hf s).mul (jr1d_zero_mode_ode v κ hκ.ne' s)
    refine hd.congr_deriv ?_
    ring
  have hconst : f x * jr1dZeroMode v κ x = f 0 * jr1dZeroMode v κ 0 :=
    is_const_of_deriv_eq_zero
      (fun s => (hprod_rate s).differentiableAt) (fun s => (hprod_rate s).deriv) x 0
  rw [jr1d_zero_mode_at_zero, mul_one] at hconst
  have hg_le_one : jr1dZeroMode v κ x ≤ 1 := by
    unfold jr1dZeroMode
    have hc1 : (1 : ℝ) ≤ Real.cosh (κ * x) := Real.one_le_cosh _
    rw [Real.rpow_neg (Real.cosh_pos _).le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hc1 (div_pos hv hκ).le)
  have hg_pos : 0 < jr1dZeroMode v κ x := jr1d_zero_mode_pos v κ x
  have habs : |f 0| = |f x| * jr1dZeroMode v κ x := by
    rw [← hconst, abs_mul, abs_of_pos hg_pos]
  nlinarith [abs_nonneg (f x)]

#print axioms ggMassSq_blochHiggs_exact
#print axioms ggMassSq_nonneg
#print axioms ggMassSq_eq_zero_iff_parallel
#print axioms ggMassSq_W_bosons_pos
#print axioms jrDiracH_blochHiggs_hermitian
#print axioms jrDiracH_blochHiggs_su2_covariant
#print axioms jr1d_zero_mode_ode
#print axioms jr1d_zero_mode_exp_decay
#print axioms jr1d_opposite_chirality_no_decay

end SeedCore.L5_GeorgiGlashowSpectrum
