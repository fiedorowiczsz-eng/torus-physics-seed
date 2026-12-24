import SeedCore.L5_BargmannPhaseAndBlochFiber
import SeedCore.L5_JR3DSymmetriesAnd4DBeta

/-!
# SeedCore.L5_BargmannChargeAndTwistedJR — Niezmienniczy ładunek Bargmanna (bez warunku `hNonzero`) i skręcona antysymetria chiralno-parzystościowa `jrDiracH`

Fala 17, Moduł 1 — domyka punkt §5.4(a) z `58_RAPORT_FALA16_BARGMANN_SUN_OPTICAL.txt` oraz formalizuje
skręconą symetrię odbicia punktowego z Testu D (`55_jr_sym.py`):

1. **Bezpośrednia niezmienniczość śladu plakietkowego `tHooftPlaquetteTrace` i ładunku `bargmannMonopoleCharge` (§5.4a):**
   - `tHooftPlaquetteTrace_su2_gauge_invariant`: ścisła niezmienniczość 4-wierzchołkowego śladu rzutników
     pod lokalnym cechowaniem `SU(2)` (`U ↦ G U Gᴴ`, `u ↦ G u`).
   - `tHooftPlaquetteTrace_hopf_invariant` i `tHooftPlaquetteTrace_determined_by_blochHiggs`:
     niezależność od lokalnej fazy Hopfa (zależność wyłącznie od pola Higgsa `blochHiggs`), **bez założenia `hNonzero`**.
   - `bargmannMonopoleCharge`: jawna definicja ładunku monopola przez dywergencję `Complex.arg (tHooftPlaquetteTrace ...) / (2π)`.
   - `bargmannMonopoleCharge_su2_gauge_invariant`, `bargmannMonopoleCharge_hopf_invariant`,
     `bargmannMonopoleCharge_determined_by_blochHiggs`, `sum_bargmannMonopoleCharge_eq_zero` — wszystkie **bez `hNonzero`**.
   - `normSq_ne_zero_of_tHooftInner_ne_zero` i `bargmannMonopoleCharge_eq_tHooft`: usunięcie nadmiarowych
     założeń o normach wierzchołków (uwaga §5.1 raportu 58); dla nieznikających iloczynów krawędziowych
     ładunek Bargmanna równa się dokładnie `latticeMonopoleCharge (tHooftLinkPhase U u) x` (stąd całkowity i `≠ 1/2`).
2. **Skręcona antysymetria chiralno-parzystościowa 3D operatora `jrDiracH` (Test D z `55_jr_sym.py`):**
   - `chiralParityTwisted`: operator `(γ⁵ ⊗ G) ∘ 𝒫` dla dowolnej hermitowskiej macierzy unitarnej `G`
     (`Gᴴ = G ∧ G * G = 1`, w szczególności `G = 1` lub `G = σ_z` jak w `pair_init`).
   - `jrDiracH_twistedChiralParity_anticomm`: ścisła antykomutacja z `jrDiracH` dla dowolnych `m, r, gY : ℝ`
     przy tle skręconym `U a (before a (ι x)) = G * (U a x)ᴴ * G` oraz `Φ (ι x) = G * Φ x * G`.
   - `jrDiracH_twisted_eigen_symm`: dokładna symetria widma `E ↦ -E`, zachowanie normy i odwrócenie znaku `jrBetaExp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_BargmannChargeAndTwistedJR

open Real Finset
open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_MonopoleChargeBianchi
open SeedCore.L5_THooftProjectionAndDirac1D
open SeedCore.L5_JR3DSymmetriesAnd4DBeta
open SeedCore.L5_BargmannPhaseAndBlochFiber
open Matrix
open scoped BigOperators

/-! ### 1. Bezpośrednia niezmienniczość `tHooftPlaquetteTrace` i ładunek Bargmanna (bez `hNonzero`) -/

section BargmannCharge
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Ścisła niezmienniczość 4-wierzchołkowego śladu plakietkowego rzutników `tHooftPlaquetteTrace`
pod lokalnym cechowaniem `SU(2)` (`U ↦ G U Gᴴ`, `u ↦ G u`), bez żadnych założeń o nieznikaniu. -/
theorem tHooftPlaquetteTrace_su2_gauge_invariant (G : GaugeField n 2)
    (hG : ∀ y : Sites n, IsSU2Mat (G y))
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (a b : Fin 3) (x : Sites n) :
    tHooftPlaquetteTrace (nonAbelianGaugeTransform G U)
        (fun y => spinorAct (G y) (u y)) a b x =
      tHooftPlaquetteTrace U u a b x := by
  have hcomm : after a (after b x) = after b (after a x) :=
    SeedCore.L3_LatticeHodge.after_comm a b x
  have hL (y : Sites n) (M : Mat2) : (G y)ᴴ * (G y * M) = M := by
    rw [← Matrix.mul_assoc, (hG y).1, Matrix.one_mul]
  have hR (y : Sites n) : (G y)ᴴ * G y = 1 := (hG y).1
  unfold tHooftPlaquetteTrace nonAbelianGaugeTransform
  simp only [blochProj_su2_covariant (hG _), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rw [hcomm]
  have hprod :
      G x * blochProj (u x) * (G x)ᴴ *
        (G x * U a x * (G (after a x))ᴴ) *
        (G (after a x) * blochProj (u (after a x)) * (G (after a x))ᴴ) *
        (G (after a x) * U b (after a x) * (G (after b (after a x)))ᴴ) *
        (G (after b (after a x)) * blochProj (u (after b (after a x))) * (G (after b (after a x)))ᴴ) *
        (G (after b (after a x)) * ((U a (after b x))ᴴ * (G (after b x))ᴴ)) *
        (G (after b x) * blochProj (u (after b x)) * (G (after b x))ᴴ) *
        (G (after b x) * ((U b x)ᴴ * (G x)ᴴ)) =
      G x *
        (blochProj (u x) * U a x *
         blochProj (u (after a x)) * U b (after a x) *
         blochProj (u (after b (after a x))) * (U a (after b x))ᴴ *
         blochProj (u (after b x)) * (U b x)ᴴ) * (G x)ᴴ := by
    simp only [Matrix.mul_assoc, hL]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR x, Matrix.one_mul]

/-- Ślad `tHooftPlaquetteTrace` zależy wyłącznie od pola Higgsa `blochHiggs` (bez `hNonzero`). -/
theorem tHooftPlaquetteTrace_determined_by_blochHiggs (U : NonAbelianLinks n 2)
    (u v : Sites n → SeedPair)
    (hSame : ∀ y : Sites n, blochHiggs (u y) = blochHiggs (v y))
    (a b : Fin 3) (x : Sites n) :
    tHooftPlaquetteTrace U v a b x = tHooftPlaquetteTrace U u a b x := by
  have hP (y : Sites n) : blochProj (v y) = blochProj (u y) := by
    unfold blochProj
    rw [← hSame y, blochHiggs_eq_imp_normSq_eq (hSame y)]
  unfold tHooftPlaquetteTrace
  simp only [hP]

/-- Ścisła niezmienniczość śladu `tHooftPlaquetteTrace` pod lokalną fazą włókna Hopfa `u y ↦ rot (χ y) • u y`. -/
theorem tHooftPlaquetteTrace_hopf_invariant (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (χ : Sites n → ℝ) (a b : Fin 3) (x : Sites n) :
    tHooftPlaquetteTrace U (fun y => rot (χ y) • u y) a b x =
      tHooftPlaquetteTrace U u a b x :=
  tHooftPlaquetteTrace_determined_by_blochHiggs U u (fun y => rot (χ y) • u y)
    (fun y => (blochHiggs_hopf_phase_invariant (χ y) (u y)).symm) a b x

/-- Bezpośrednia definicja ładunku monopola ’t Hoofta w postaci Bargmanna (określona wszędzie, także bez `hNonzero`). -/
def bargmannMonopoleCharge (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (x : Sites n) : ℝ :=
  ((Complex.arg (tHooftPlaquetteTrace U u 1 2 (after 0 x)) -
    Complex.arg (tHooftPlaquetteTrace U u 1 2 x)) +
   (Complex.arg (tHooftPlaquetteTrace U u 2 0 (after 1 x)) -
    Complex.arg (tHooftPlaquetteTrace U u 2 0 x)) +
   (Complex.arg (tHooftPlaquetteTrace U u 0 1 (after 2 x)) -
    Complex.arg (tHooftPlaquetteTrace U u 0 1 x))) / (2 * Real.pi)

/-- Bezpośrednia niezmienniczość `SU(2)` ładunku Bargmanna (bez założenia `hNonzero`). -/
theorem bargmannMonopoleCharge_su2_gauge_invariant (G : GaugeField n 2)
    (hG : ∀ y : Sites n, IsSU2Mat (G y))
    (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) (x : Sites n) :
    bargmannMonopoleCharge (nonAbelianGaugeTransform G U)
        (fun y => spinorAct (G y) (u y)) x =
      bargmannMonopoleCharge U u x := by
  unfold bargmannMonopoleCharge
  simp only [tHooftPlaquetteTrace_su2_gauge_invariant G hG U u]

/-- Ładunek Bargmanna zależy wyłącznie od pola Higgsa `blochHiggs` (bez założenia `hNonzero`). -/
theorem bargmannMonopoleCharge_determined_by_blochHiggs (U : NonAbelianLinks n 2)
    (u v : Sites n → SeedPair)
    (hSame : ∀ y : Sites n, blochHiggs (u y) = blochHiggs (v y)) (x : Sites n) :
    bargmannMonopoleCharge U v x = bargmannMonopoleCharge U u x := by
  unfold bargmannMonopoleCharge
  simp only [tHooftPlaquetteTrace_determined_by_blochHiggs U u v hSame]

/-- Bezpośrednia niezmienniczość ładunku Bargmanna pod lokalną fazą Hopfa `u y ↦ rot (χ y) • u y` (bez `hNonzero`). -/
theorem bargmannMonopoleCharge_hopf_invariant (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (χ : Sites n → ℝ) (x : Sites n) :
    bargmannMonopoleCharge U (fun y => rot (χ y) • u y) x = bargmannMonopoleCharge U u x :=
  bargmannMonopoleCharge_determined_by_blochHiggs U u (fun y => rot (χ y) • u y)
    (fun y => (blochHiggs_hopf_phase_invariant (χ y) (u y)).symm) x

/-- Całkowity ładunek Bargmanna na dowolnym okresowym 3-torusie `Sites n` zawsze wynosi `0` (bez `hNonzero`). -/
theorem sum_bargmannMonopoleCharge_eq_zero (U : NonAbelianLinks n 2) (u : Sites n → SeedPair) :
    (∑ x : Sites n, bargmannMonopoleCharge U u x) = 0 := by
  have hAxis (a b c : Fin 3) :
      (∑ x : Sites n, (Complex.arg (tHooftPlaquetteTrace U u b c (after a x)) -
        Complex.arg (tHooftPlaquetteTrace U u b c x))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hsh : (∑ x : Sites n, Complex.arg (tHooftPlaquetteTrace U u b c (after a x))) =
        ∑ x : Sites n, Complex.arg (tHooftPlaquetteTrace U u b c x) :=
      Equiv.sum_comp (translation (n := n) a) (fun y => Complex.arg (tHooftPlaquetteTrace U u b c y))
    rw [hsh, sub_self]
  unfold bargmannMonopoleCharge
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hAxis 0 1 2, hAxis 1 2 0, hAxis 2 0 1]
  simp

private lemma eq_zero_of_normSq_zero {w : SeedPair} (hw : normSq w = 0) : w = (0, 0) := by
  have hre := normSq_re_im w
  rw [hw] at hre
  have h1 : w.1.re = 0 := by nlinarith [sq_nonneg w.1.re, sq_nonneg w.1.im, sq_nonneg w.2.re, sq_nonneg w.2.im]
  have h2 : w.1.im = 0 := by nlinarith [sq_nonneg w.1.re, sq_nonneg w.1.im, sq_nonneg w.2.re, sq_nonneg w.2.im]
  have h3 : w.2.re = 0 := by nlinarith [sq_nonneg w.1.re, sq_nonneg w.1.im, sq_nonneg w.2.re, sq_nonneg w.2.im]
  have h4 : w.2.im = 0 := by nlinarith [sq_nonneg w.1.re, sq_nonneg w.1.im, sq_nonneg w.2.re, sq_nonneg w.2.im]
  exact Prod.ext (Complex.ext h1 h2) (Complex.ext h3 h4)

/-- Usunięcie nadmiarowości założeń z §5.1 raportu 58:
nieznikanie iloczynu krawędziowego `tHooftInner U u a x ≠ 0` automatycznie wymusza
nieznikanie norm spinorów na obu końcach krawędzi. -/
theorem normSq_ne_zero_of_tHooftInner_ne_zero (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (a : Fin 3) (x : Sites n) (he : tHooftInner U u a x ≠ 0) :
    normSq (u x) ≠ 0 ∧ normSq (u (after a x)) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h0
    apply he
    have hu0 : u x = (0, 0) := eq_zero_of_normSq_zero h0
    unfold tHooftInner
    rw [hu0]
    simp [pairInner]
  · intro h0
    apply he
    have hu0 : u (after a x) = (0, 0) := eq_zero_of_normSq_zero h0
    unfold tHooftInner
    rw [hu0]
    simp [pairInner, spinorAct, linearStep]

/-- **Zgodność ładunku Bargmanna z ładunkiem ’t Hoofta (bez nadmiarowych założeń o normach!):**
jeśli `∀ a y, tHooftInner U u a y ≠ 0`, to `bargmannMonopoleCharge U u x` równa się dokładnie
`latticeMonopoleCharge (tHooftLinkPhase U u) x` (stąd jest liczbą całkowitą i `≠ 1/2`). -/
theorem bargmannMonopoleCharge_eq_tHooft (U : NonAbelianLinks n 2) (u : Sites n → SeedPair)
    (he : ∀ (a : Fin 3) (y : Sites n), tHooftInner U u a y ≠ 0) (x : Sites n) :
    bargmannMonopoleCharge U u x = latticeMonopoleCharge (tHooftLinkPhase U u) x ∧
    (∃ m : ℤ, bargmannMonopoleCharge U u x = m) ∧
    bargmannMonopoleCharge U u x ≠ 1 / 2 := by
  have hn : ∀ y : Sites n, normSq (u y) ≠ 0 :=
    fun y => (normSq_ne_zero_of_tHooftInner_ne_zero U u 0 y (he 0 y)).1
  have hEq : bargmannMonopoleCharge U u x = latticeMonopoleCharge (tHooftLinkPhase U u) x :=
    (tHooftMonopoleCharge_eq_bargmann_div U u hn he x).symm
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]; exact tHooftMonopoleCharge_isInt U u x
  · rw [hEq]; exact tHooftMonopoleCharge_no_half U u x

end BargmannCharge

/-! ### 2. Skręcona antysymetria chiralno-parzystościowa `(γ⁵ ⊗ G) ∘ 𝒫` dla 3D operatora `jrDiracH` -/

section TwistedJR3D
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Skręcony operator chiralno-parzystościowy `(γ⁵ ⊗ G) ∘ 𝒫` na dublecie 3D (dla `G = 1` daje `chiralParity`,
dla `G = σ_z` odpowiada skręconemu tłu pary monopol–antymonopol z Testu D w `55_jr_sym.py`). -/
def chiralParityTwisted (G : Mat2) (ι : Sites n → Sites n) (Ψ : DoubletField n) : DoubletField n :=
  fun x => isoActSpinor G (chiralParity ι Ψ x)

private lemma isoActPair_mul_aux (A B : Mat2) (ψ : Fin 2 → SeedPair) :
    isoActPair (A * B) ψ = isoActPair A (isoActPair B ψ) := by
  funext i
  apply Prod.ext <;>
  · simp only [isoActPair, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

private lemma isoActPair_neg_aux (M : Mat2) (ψ : Fin 2 → SeedPair) (i : Fin 2) :
    isoActPair M (fun j => -ψ j) i = -isoActPair M ψ i := by
  apply Prod.ext <;>
  · simp only [isoActPair, Prod.fst_neg, Prod.snd_neg, mul_neg, Finset.sum_neg_distrib]

private lemma pauli_neg_tw (a : Fin 3) (u : SeedPair) : pauli a (-u) = -pauli a u := by
  fin_cases a <;>
  · apply Prod.ext <;> simp [pauli, linearStep]

private lemma isoActSpinor_neg_aux (M : Mat2) (ψ : IsoSpinor) (i : Fin 2) :
    isoActSpinor M (fun j => -ψ j) i = -isoActSpinor M ψ i := by
  apply Prod.ext
  · exact isoActPair_neg_aux M (fun j => (ψ j).1) i
  · exact isoActPair_neg_aux M (fun j => (ψ j).2) i

private lemma pairInner_isoActPair_unitary {G : Mat2} (hG : IsUnitaryMat G)
    (u v : Fin 2 → SeedPair) :
    (∑ i : Fin 2, pairInner (isoActPair G u i) (isoActPair G v i)) =
      ∑ i : Fin 2, pairInner (u i) (v i) := by
  have hAdj (M : Mat2) (a b : Fin 2 → SeedPair) :
      (∑ i : Fin 2, pairInner (a i) (isoActPair M b i)) =
        ∑ j : Fin 2, pairInner (isoActPair Mᴴ a j) (b j) := by
    have hR : (∑ i : Fin 2, pairInner (a i) (isoActPair M b i)) =
        ∑ i : Fin 2, ∑ j : Fin 2, M i j * pairInner (a i) (b j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [pairInner, isoActPair, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pairInner, isoActPair, Matrix.conjTranspose_apply, star_sum, star_mul',
      Finset.sum_mul, ← Finset.sum_add_distrib, star_star]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hAdj G (isoActPair G u) v, ← isoActPair_mul_aux, hG.1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : isoActPair (1 : Mat2) u j = u j := by
    apply Prod.ext <;> simp [isoActPair, Matrix.one_apply]
  rw [h1]

/-- **Skręcona 3D antysymetria chiralno-parzystościowa operatora `jrDiracH`:**
dla DOWOLNYCH `m, r, gY : ℝ`, dowolnej hermitowskiej inwolucji macierzowej `G` (`Gᴴ = G ∧ G * G = 1`,
np. `G = 1` lub `G = σ_z`), inwolucji przestrzennej `ι` odwracającej kroki oraz skręconego tła
`U a (before a (ι x)) = G * (U a x)ᴴ * G` i `Φ (ι x) = G * Φ x * G` zachodzi ściśle:
`jrDiracH m r gY U Φ (chiralParityTwisted G ι Ψ) x i = -(chiralParityTwisted G ι (jrDiracH m r gY U Φ Ψ) x i)`. -/
theorem jrDiracH_twistedChiralParity_anticomm (m r gY : ℝ)
    (G : Mat2) (hGherm : Gᴴ = G) (hGsq : G * G = 1)
    (ι : Sites n → Sites n) (hInv : ∀ x, ι (ι x) = x)
    (hStep : ∀ a x, ι (after a x) = before a (ι x))
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (hU : ∀ a x, U a (before a (ι x)) = G * (U a x)ᴴ * G)
    (hΦ : ∀ x, Φ (ι x) = G * Φ x * G)
    (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    jrDiracH m r gY U Φ (chiralParityTwisted G ι Ψ) x i =
      -(chiralParityTwisted G ι (jrDiracH m r gY U Φ Ψ) x i) := by
  have hGunit : IsUnitaryMat G := ⟨by rw [hGherm]; exact hGsq, by rw [hGherm]; exact hGsq⟩
  let Gconst : GaugeField n 2 := fun _ => G
  let Utw : NonAbelianLinks n 2 := fun a y => G * U a y * G
  let Φtw : Sites n → Mat2 := fun y => G * Φ y * G
  have hU_eq : nonAbelianGaugeTransform Gconst Utw = U := by
    funext a y
    unfold nonAbelianGaugeTransform Gconst Utw
    rw [hGherm]
    calc G * (G * U a y * G) * G = (G * G) * U a y * (G * G) := by simp only [Matrix.mul_assoc]
      _ = U a y := by rw [hGsq, Matrix.one_mul, Matrix.mul_one]
  have hΦ_eq : (fun y => Gconst y * Φtw y * (Gconst y)ᴴ) = Φ := by
    funext y
    unfold Gconst Φtw
    rw [hGherm]
    calc G * (G * Φ y * G) * G = (G * G) * Φ y * (G * G) := by simp only [Matrix.mul_assoc]
      _ = Φ y := by rw [hGsq, Matrix.one_mul, Matrix.mul_one]
  have hCov := jrDiracH_su2_gauge_covariant m r gY Gconst (fun _ => hGunit) Utw Φtw (chiralParity ι Ψ) x
  rw [hU_eq, hΦ_eq] at hCov
  have hStepB (a : Fin 3) (y : Sites n) : ι (before a y) = after a (ι y) := by
    have h1 := hStep a (before a y)
    rw [after_before] at h1
    have h2 := congrArg (after a) h1
    rw [after_before] at h2
    exact h2.symm
  have hUtw_after (a : Fin 3) (y : Sites n) : Utw a y = (U a (before a (ι y)))ᴴ := by
    unfold Utw
    rw [hU a y, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hGherm, Matrix.mul_assoc]
  have hUtw_before (a : Fin 3) (y : Sites n) : (Utw a (before a y))ᴴ = U a (ι y) := by
    unfold Utw
    have h1 := hU a (ι y)
    rw [hInv y] at h1
    rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hGherm,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hGherm]
    simp only [Matrix.mul_assoc]
    rw [hGsq, Matrix.mul_one, ← Matrix.mul_assoc, hGsq, Matrix.one_mul]
  have hΦtw_eq (y : Sites n) : Φtw y = Φ (ι y) := (hΦ y).symm
  have hCore (j : Fin 2) :
      jrDiracH m r gY Utw Φtw (chiralParity ι Ψ) x j =
        -(chiralParity ι (jrDiracH m r gY U Φ Ψ) x j) := by
    have hCovD (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
        jrCovDiff Utw a (fun y => ψ (ι y)) x j = -jrCovDiff U a ψ (ι x) j := by
      unfold jrCovDiff
      beta_reduce
      rw [hStep a x, hStepB a x, hUtw_after a x, hUtw_before a x, ← smul_neg, neg_sub]
    have hCovDNeg (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
        jrCovDiff Utw a (fun y k => -(ψ (ι y) k)) x j = jrCovDiff U a ψ (ι x) j := by
      unfold jrCovDiff
      beta_reduce
      rw [hStep a x, hStepB a x, hUtw_after a x, hUtw_before a x, isoActPair_neg_aux, isoActPair_neg_aux]
      have hsub : -(isoActPair (U a (before a (ι x)))ᴴ (ψ (before a (ι x))) j) -
          -(isoActPair (U a (ι x)) (ψ (after a (ι x))) j) =
          isoActPair (U a (ι x)) (ψ (after a (ι x))) j -
          isoActPair (U a (before a (ι x)))ᴴ (ψ (before a (ι x))) j := by abel
      rw [hsub]
    have hKinPos (ψ : Sites n → Fin 2 → SeedPair) :
        jrWeylKin 1 Utw (fun y => ψ (ι y)) x j = -jrWeylKin 1 U ψ (ι x) j := by
      unfold jrWeylKin
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hCovD a ψ, pauli_neg_tw, smul_neg]
    have hKinNeg (ψ : Sites n → Fin 2 → SeedPair) :
        jrWeylKin (-1) Utw (fun y k => -(ψ (ι y) k)) x j = jrWeylKin (-1) U ψ (ι x) j := by
      unfold jrWeylKin
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hCovDNeg a ψ]
    have hWil (ψ : Sites n → Fin 2 → SeedPair) :
        jrWilsonLap Utw (fun y => ψ (ι y)) x j = jrWilsonLap U ψ (ι x) j := by
      unfold jrWilsonLap
      refine Finset.sum_congr rfl fun a _ => ?_
      beta_reduce
      rw [hStep a x, hStepB a x, hUtw_after a x, hUtw_before a x]
      abel
    have hWilNeg (ψ : Sites n → Fin 2 → SeedPair) :
        jrWilsonLap Utw (fun y k => -(ψ (ι y) k)) x j = -jrWilsonLap U ψ (ι x) j := by
      unfold jrWilsonLap
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      beta_reduce
      rw [hStep a x, hStepB a x, hUtw_after a x, hUtw_before a x,
          isoActPair_neg_aux, isoActPair_neg_aux, smul_neg]
      abel
    unfold jrDiracH chiralParity
    apply Prod.ext
    · change jrWeylKin 1 Utw (fun y k => (Ψ (ι y) k).1) x j +
          (m : ℂ) • (-(Ψ (ι x) j).2) +
          ((r / 2 : ℝ) : ℂ) • jrWilsonLap Utw (fun y k => -(Ψ (ι y) k).2) x j +
          ((-(gY : ℂ) * Complex.I)) • isoActPair (Φtw x) (fun k => -(Ψ (ι x) k).2) j =
        -(jrWeylKin 1 U (fun y k => (Ψ y k).1) (ι x) j +
          (m : ℂ) • (Ψ (ι x) j).2 +
          ((r / 2 : ℝ) : ℂ) • jrWilsonLap U (fun y k => (Ψ y k).2) (ι x) j +
          ((-(gY : ℂ) * Complex.I)) • isoActPair (Φ (ι x)) (fun k => (Ψ (ι x) k).2) j)
      rw [hKinPos (fun y k => (Ψ y k).1), hWilNeg (fun y k => (Ψ y k).2), isoActPair_neg_aux,
        hΦtw_eq x, smul_neg, smul_neg, smul_neg]
      abel
    · change jrWeylKin (-1) Utw (fun y k => -(Ψ (ι y) k).2) x j +
          (m : ℂ) • (Ψ (ι x) j).1 +
          ((r / 2 : ℝ) : ℂ) • jrWilsonLap Utw (fun y k => (Ψ (ι y) k).1) x j +
          (((gY : ℂ) * Complex.I)) • isoActPair (Φtw x) (fun k => (Ψ (ι x) k).1) j =
        -(-(jrWeylKin (-1) U (fun y k => (Ψ y k).2) (ι x) j +
          (m : ℂ) • (Ψ (ι x) j).1 +
          ((r / 2 : ℝ) : ℂ) • jrWilsonLap U (fun y k => (Ψ y k).1) (ι x) j +
          (((gY : ℂ) * Complex.I)) • isoActPair (Φ (ι x)) (fun k => (Ψ (ι x) k).1) j))
      rw [hKinNeg (fun y k => (Ψ y k).2), hWil (fun y k => (Ψ y k).1), hΦtw_eq x, neg_neg]
  have hCoreFun : jrDiracH m r gY Utw Φtw (chiralParity ι Ψ) x =
      fun j => -(chiralParity ι (jrDiracH m r gY U Φ Ψ) x j) := funext hCore
  have hFinal := congrFun hCov i
  change jrDiracH m r gY U Φ (chiralParityTwisted G ι Ψ) x i =
      isoActSpinor G (jrDiracH m r gY Utw Φtw (chiralParity ι Ψ) x) i at hFinal
  rw [hFinal, hCoreFun, isoActSpinor_neg_aux]
  rfl

/-- **Skręcona symetria widma `±E`, zachowanie normy i odwrócenie `⟨β⟩` dla 3D operatora `jrDiracH`:**
obejmuje bezpośrednio konfigurację pary monopol–antymonopol z globalnym obrotem `G = σ_z` (Test D). -/
theorem jrDiracH_twisted_eigen_symm (m r gY E : ℝ)
    (G : Mat2) (hGherm : Gᴴ = G) (hGsq : G * G = 1)
    (ι : Sites n → Sites n) (hInv : ∀ x, ι (ι x) = x)
    (hStep : ∀ a x, ι (after a x) = before a (ι x))
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (hU : ∀ a x, U a (before a (ι x)) = G * (U a x)ᴴ * G)
    (hΦ : ∀ x, Φ (ι x) = G * Φ x * G)
    (Ψ : DoubletField n)
    (hEig : ∀ x i, jrDiracH m r gY U Φ Ψ x i = (E : ℂ) • Ψ x i) :
    (∀ x i, jrDiracH m r gY U Φ (chiralParityTwisted G ι Ψ) x i =
        ((-E : ℝ) : ℂ) • chiralParityTwisted G ι Ψ x i) ∧
    (∑ x : Sites n, jrDensity (chiralParityTwisted G ι Ψ x)) = ∑ x : Sites n, jrDensity (Ψ x) ∧
    jrBetaExp (chiralParityTwisted G ι Ψ) = -jrBetaExp Ψ := by
  have hGunit : IsUnitaryMat G := ⟨by rw [hGherm]; exact hGsq, by rw [hGherm]; exact hGsq⟩
  let eι : Sites n ≃ Sites n := ⟨ι, ι, hInv, hInv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x i
    rw [jrDiracH_twistedChiralParity_anticomm m r gY G hGherm hGsq ι hInv hStep U Φ hU hΦ Ψ x i]
    have hlin (c : ℂ) (φ : IsoSpinor) :
        isoActSpinor G (fun j => c • φ j) i = c • isoActSpinor G φ i := by
      apply Prod.ext <;>
      · simp only [isoActSpinor, isoActPair, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Finset.mul_sum, Prod.mk.injEq]
        constructor <;> exact Finset.sum_congr rfl fun j _ => by ring
    have hch : chiralParity ι (jrDiracH m r gY U Φ Ψ) x =
        fun j => (E : ℂ) • chiralParity ι Ψ x j := by
      funext j
      unfold chiralParity
      rw [hEig (ι x) j]
      apply Prod.ext <;> simp [smul_neg]
    unfold chiralParityTwisted
    rw [hch, hlin]
    apply Prod.ext <;> simp [neg_smul]
  · have hpt (x : Sites n) : jrDensity (chiralParityTwisted G ι Ψ x) = jrDensity (Ψ (ι x)) := by
      have hC : ((jrDensity (chiralParityTwisted G ι Ψ x) : ℝ) : ℂ) = ((jrDensity (Ψ (ι x)) : ℝ) : ℂ) := by
        have hsum (φ : IsoSpinor) :
            ((jrDensity φ : ℝ) : ℂ) =
              (∑ i : Fin 2, pairInner (φ i).1 (φ i).1) + (∑ i : Fin 2, pairInner (φ i).2 (φ i).2) := by
          unfold jrDensity diracDensity
          push_cast
          rw [Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => (pairInner_self _).symm
        rw [hsum, hsum]
        unfold chiralParityTwisted isoActSpinor
        rw [pairInner_isoActPair_unitary hGunit, pairInner_isoActPair_unitary hGunit]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [chiralParity, pairInner]
      exact_mod_cast hC
    simp_rw [hpt]
    exact Equiv.sum_comp eι (fun y => jrDensity (Ψ y))
  · have hpt (x : Sites n) :
        (∑ i : Fin 2, (pairInner (chiralParityTwisted G ι Ψ x i).1 (chiralParityTwisted G ι Ψ x i).2 +
            pairInner (chiralParityTwisted G ι Ψ x i).2 (chiralParityTwisted G ι Ψ x i).1).re) =
        -(∑ i : Fin 2, (pairInner (Ψ (ι x) i).1 (Ψ (ι x) i).2 +
            pairInner (Ψ (ι x) i).2 (Ψ (ι x) i).1).re) := by
      have hsumC :
          (∑ i : Fin 2, (pairInner (chiralParityTwisted G ι Ψ x i).1 (chiralParityTwisted G ι Ψ x i).2 +
              pairInner (chiralParityTwisted G ι Ψ x i).2 (chiralParityTwisted G ι Ψ x i).1)) =
          -(∑ i : Fin 2, (pairInner (Ψ (ι x) i).1 (Ψ (ι x) i).2 +
              pairInner (Ψ (ι x) i).2 (Ψ (ι x) i).1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        unfold chiralParityTwisted isoActSpinor
        rw [pairInner_isoActPair_unitary hGunit, pairInner_isoActPair_unitary hGunit]
        rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [chiralParity, pairInner]; ring
      have hre := congrArg Complex.re hsumC
      simpa [Complex.re_sum, Complex.neg_re] using hre
    unfold jrBetaExp
    simp_rw [hpt, Finset.sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp eι (fun y => ∑ i : Fin 2, (pairInner (Ψ y i).1 (Ψ y i).2 +
      pairInner (Ψ y i).2 (Ψ y i).1).re)

end TwistedJR3D

#print axioms tHooftPlaquetteTrace_su2_gauge_invariant
#print axioms tHooftPlaquetteTrace_determined_by_blochHiggs
#print axioms tHooftPlaquetteTrace_hopf_invariant
#print axioms bargmannMonopoleCharge_su2_gauge_invariant
#print axioms bargmannMonopoleCharge_determined_by_blochHiggs
#print axioms bargmannMonopoleCharge_hopf_invariant
#print axioms sum_bargmannMonopoleCharge_eq_zero
#print axioms normSq_ne_zero_of_tHooftInner_ne_zero
#print axioms bargmannMonopoleCharge_eq_tHooft
#print axioms jrDiracH_twistedChiralParity_anticomm
#print axioms jrDiracH_twisted_eigen_symm

end SeedCore.L5_BargmannChargeAndTwistedJR
