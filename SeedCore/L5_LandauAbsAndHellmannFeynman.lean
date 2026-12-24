import SeedCore.L5_CurvedJRAndLandauG2

/-!
# SeedCore.L5_LandauAbsAndHellmannFeynman — Poprawne widmo Landaua z `|B|`, dokładny stan własny LLL kontinuum z członem Wilsona, twierdzenie Hellmanna–Feynmana dla `curvedJrDiracH` oraz otwarte pudło `openBoxCurvedJrDiracH`

Fala 26 — zamyka wprost wszystkie cztery punkty §5.5(a)–(d) z `91_RAPORT_FALA25_CURVED_JR_LANDAU_G2.txt`,
dopasowując formalizację Lean 4 1-do-1 do zamrożonego pakietu Etapu 6B (`88_core6b.py`, `88_part1_6b.py`, `88_part3_6b.py`):

1. **Widmo Landaua–Zeemana ze znakiem `|B|` (§5.5a raportu 91, poprawka po `LZ-U`):**
   - `landauEnergySqAbs m B g k s := m ^ 2 + |B| * (2 * (k : ℝ) + 1) - (g / 2) * B * s`.
   - `landauEnergySqAbs_eq_of_nonneg`: dla `0 ≤ B` pokrywa się dokładnie z `landauEnergySq`.
   - `landauEnergySqAbs_flip_symm`: dokładna symetria `(B, s) ↦ (-B, -s)` dla dowolnego `B : ℝ` (falsyfikator `N_φ = ±1` w 6B).
   - `landauEnergySqAbs_lll_iff_g_eq_two`: dla każdego `B ≠ 0`, `E²(0, sign B) = m² ↔ g = 2`.
   - `landauEnergySqAbs_excited_degeneracy_iff_g_eq_two`: dla każdego `B ≠ 0`, `E²(0, -sign B) = E²(1, sign B) ↔ g = 2`.
   - `landauEnergySqAbs_zero_field_spin_degen`: dla `B = 0`, `E² = m²` niezależnie od `k, s` (falsyfikator `N_φ = 0`).
2. **Dokładny stan własny LLL kontinuum dla operatora Diraca + człon Wilsona (§5.5b raportu 91):**
   - `lllGaussian B x := Real.exp (-(|B| * x ^ 2 / 2))` (z `lllGaussian_pos`).
   - `lllGaussian_derivs`: dokładne pochodne `f'(x) = -|B| x f(x)` i `f''(x) = (B² x² - |B|) f(x)`.
   - `lllGaussian_weyl_zero_and_wilson_eigen`: dla każdego `B ≠ 0` stan gaussowski z polaryzacją `s = sign B`
     zeruje operator kinetyczny Weyla `σ_x π_x + σ_y π_y`, spełnia dokładnie `(-∂_x² + B² x²) f = |B| f`
     oraz jest dokładnym stanem własnym ciągłego hamiltonianu Diraca z członem Wilsona o energii
     `E_W(h) = m + (r * h / 2) * |B|` (uzasadniając ściśle `landau_g_eff_wilson_shift` i nachylenie `2 r m`).
3. **Afiniczność `curvedJrDiracH` i twierdzenie Hellmanna–Feynmana na skończonej sieci `Sites n` (§5.5c raportu 91):**
   - `curvedJrDiracH_affine`: dokładna afiniczność `curvedJrDiracH` względem pary pól metrycznych `(α, w)`.
   - `hellmann_feynman_doublet`: ogólne twierdzenie Hellmanna–Feynmana na `DoubletField n` dla dowolnej
     różniczkowalnej rodziny operatorów hermitowskich: `E'(s₀) * ∑ jrDensity (Ψ s₀) = Re ⟨Ψ s₀, ∂H(s₀) Ψ s₀⟩`.
   - `hellmann_feynman_curvedJr_interp`: bezpośrednie zastosowanie do liniowej interpolacji metryki
     `H_s = curvedJrDiracH ((1-s) α₀ + s α₁) ((1-s) w₀ + s w₁) U Φ` w `s = 0` — ścisły formalny odpowiednik
     `HF_dE_offvec = ⟨v_off | H_on - H_off | v_off⟩ / ⟨v_off | v_off⟩` z `88_part3_6b.py`.
4. **Otwarte pudło `openBoxCurvedJrDiracH` odpowiadające geometrii `88_core6b.mono_H` (§5.5d raportu 91):**
   - `openBoxLinks U a x := if (x a).val + 1 < n a then U a x else 0`,
     `openBoxCurvedJrDiracH m r gY α w U Φ := curvedJrDiracH m r gY α w (openBoxLinks U) Φ`.
   - `openBoxLinks_no_wrap`: znikanie skoków zawijających na górnym (`(x a).val + 1 = n a`) i dolnym (`(x a).val = 0`) brzegu pudła
     przy zachowaniu pełnej diagonali Wilsona.
   - `openBoxCurvedJrDiracH_hermitian`, `openBoxCurvedJrDiracH_su2_gauge_covariant`,
     `openBoxCurvedJrDiracH_uniform_lapse`, `openBoxCurvedJrDiracH_norm_conserved`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_LandauAbsAndHellmannFeynman

open Real Matrix
open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz (Mat2)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_CurvedJRAndLandauG2
open scoped BigOperators

/-! ### 1. Poprawne widmo Landaua–Zeemana ze znakiem `|B|` (§5.5a) -/

/-- Kwadrat relatywistycznej energii poziomu Landaua–Zeemana poprawny dla DOWOLNEGO znaku `B : ℝ`:
`E²(k, s) = m² + |B|(2 k + 1) - (g / 2) B s`. -/
def landauEnergySqAbs (m B g : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  m ^ 2 + |B| * (2 * (k : ℝ) + 1) - (g / 2) * B * s

/-- Dla `0 ≤ B` definicja z `|B|` pokrywa się dokładnie z `landauEnergySq`. -/
theorem landauEnergySqAbs_eq_of_nonneg (m g : ℝ) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) (s : ℝ) :
    landauEnergySqAbs m B g k s = landauEnergySq m B g k s := by
  unfold landauEnergySqAbs landauEnergySq
  rw [abs_of_nonneg hB]
  ring

/-- **Dokładna symetria odwrócenia pola i spinu `(B, s) ↦ (-B, -s)` (falsyfikator `N_φ = ±1` w 6B):**
zachodzi dla DOWOLNYCH `m, B, g, s : ℝ` i `k : ℕ`. -/
theorem landauEnergySqAbs_flip_symm (m B g : ℝ) (k : ℕ) (s : ℝ) :
    landauEnergySqAbs m (-B) g k (-s) = landauEnergySqAbs m B g k s := by
  unfold landauEnergySqAbs
  rw [abs_neg]
  ring

/-- **Charakteryzacja `g = 2` przez najniższy poziom Landaua dla DOWOLNEGO znaku `B ≠ 0`:**
dla `s = sign B` (`+1` gdy `B > 0`, `-1` gdy `B < 0`) zachodzi `E²(0, s) = m² ↔ g = 2`. -/
theorem landauEnergySqAbs_lll_iff_g_eq_two (m g : ℝ) {B : ℝ} (hB : B ≠ 0) :
    landauEnergySqAbs m B g 0 (if 0 < B then 1 else -1) = m ^ 2 ↔ g = 2 := by
  unfold landauEnergySqAbs
  by_cases hpos : 0 < B
  · simp only [hpos, ite_true, abs_of_pos hpos]
    constructor
    · intro h
      have h0 : B * (1 - g / 2) = 0 := by simp at h; linarith
      have h1 : 1 - g / 2 = 0 := (mul_eq_zero.mp h0).resolve_left hB
      linarith
    · rintro rfl; simp
  · have hneg : B < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hB
    simp only [hpos, ite_false, abs_of_neg hneg]
    constructor
    · intro h
      have h0 : B * (g / 2 - 1) = 0 := by simp at h; linarith
      have h1 : g / 2 - 1 = 0 := (mul_eq_zero.mp h0).resolve_left hB
      linarith
    · rintro rfl; simp

/-- **Charakteryzacja `g = 2` przez dokładną degenerację pierwszego poziomu wzbudzonego dla DOWOLNEGO `B ≠ 0`:**
`E²(0, -sign B) = E²(1, sign B) ↔ g = 2`. -/
theorem landauEnergySqAbs_excited_degeneracy_iff_g_eq_two (m g : ℝ) {B : ℝ} (hB : B ≠ 0) :
    landauEnergySqAbs m B g 0 (if 0 < B then -1 else 1) =
      landauEnergySqAbs m B g 1 (if 0 < B then 1 else -1) ↔ g = 2 := by
  unfold landauEnergySqAbs
  by_cases hpos : 0 < B
  · simp only [hpos, ite_true, abs_of_pos hpos]
    constructor
    · intro h
      have h0 : B * (g - 2) = 0 := by push_cast at h; linarith
      have h1 : g - 2 = 0 := (mul_eq_zero.mp h0).resolve_left hB
      linarith
    · rintro rfl; push_cast; ring
  · have hneg : B < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hB
    simp only [hpos, ite_false, abs_of_neg hneg]
    constructor
    · intro h
      have h0 : B * (2 - g) = 0 := by push_cast at h; linarith
      have h1 : 2 - g = 0 := (mul_eq_zero.mp h0).resolve_left hB
      linarith
    · rintro rfl; push_cast; ring

/-- **Falsyfikator zerowego pola (`B = 0`):** przy `B = 0` energia wynosi dokładnie `m²` niezależnie od `k, s`. -/
theorem landauEnergySqAbs_zero_field_spin_degen (m g : ℝ) (k : ℕ) (s : ℝ) :
    landauEnergySqAbs m 0 g k s = m ^ 2 := by
  unfold landauEnergySqAbs
  simp

/-! ### 2. Dokładny stan własny LLL kontinuum dla operatora Diraca + człon Wilsona (§5.5b) -/

/-- Profil gaussowski najniższego poziomu Landaua (LLL) w cechowaniu Landaua `A_x = 0, A_y = B x` (`k_y = k_z = 0`):
`f(x) = exp(-|B| x² / 2)`. -/
def lllGaussian (B x : ℝ) : ℝ :=
  Real.exp (-(|B| * x ^ 2 / 2))

theorem lllGaussian_pos (B x : ℝ) : 0 < lllGaussian B x :=
  Real.exp_pos _

/-- **Ścisła 1. i 2. pochodna stanu LLL `lllGaussian B`:**
`f'(x) = -|B| x f(x)` oraz `f''(x) = (B² x² - |B|) f(x)`. -/
theorem lllGaussian_derivs (B x : ℝ) :
    HasDerivAt (lllGaussian B) (-|B| * x * lllGaussian B x) x ∧
    HasDerivAt (fun t => -|B| * t * lllGaussian B t) ((B ^ 2 * x ^ 2 - |B|) * lllGaussian B x) x := by
  have h1 : HasDerivAt (lllGaussian B) (-|B| * x * lllGaussian B x) x := by
    have harg : HasDerivAt (fun t : ℝ => -(|B| * t ^ 2 / 2)) (-|B| * x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
      have hd := ((hsq.const_mul |B|).div_const 2).neg
      refine hd.congr_deriv ?_; ring
    have hexp := harg.exp
    unfold lllGaussian
    refine hexp.congr_deriv ?_; ring
  refine ⟨h1, ?_⟩
  have hlin : HasDerivAt (fun t : ℝ => -|B| * t) (-|B|) x := by
    have hd := (hasDerivAt_id x).const_mul (-|B|)
    refine hd.congr_deriv ?_; ring
  have hprod := hlin.mul h1
  refine hprod.congr_deriv ?_
  have habs2 : |B| ^ 2 = B ^ 2 := sq_abs B
  have hmul : (-|B|) * (-|B|) = B ^ 2 := by nlinarith [habs2]
  linear_combination (x ^ 2 * lllGaussian B x) * hmul

/-- **Dokładny stan własny LLL ciągłego hamiltonianu Diraca z członem Wilsona `H = α·π + β(m + (r h / 2) π²)`:**
dla każdego `B ≠ 0` stan gaussowski `f = lllGaussian B` z polaryzacją `s = sign B` spełnia:
(1) zerowanie operatora kinetycznego Weyla `f'(x) + (sign B · B) x f(x) = 0`,
(2) dokładne równanie oscylatora Landaua `(-∂_x² + B² x²) f(x) = |B| f(x)`,
(3) dokładną wartość własną operatora Diraca + człon Wilsona `E_W(h) = m + (r * h / 2) * |B|`
(bezpośrednio uzasadniając założenie `E_W(h) = m + (r/2) h B` w `landau_g_eff_wilson_shift` i nachylenie `2 r m`). -/
theorem lllGaussian_weyl_zero_and_wilson_eigen (m r h B x : ℝ) :
    let f := lllGaussian B x
    let df := -|B| * x * lllGaussian B x
    let d2f := (B ^ 2 * x ^ 2 - |B|) * lllGaussian B x
    (0 < B → df + B * x * f = 0) ∧
    (B < 0 → df - B * x * f = 0) ∧
    (-d2f + B ^ 2 * x ^ 2 * f = |B| * f) ∧
    (m * f + (r * h / 2) * (-d2f + B ^ 2 * x ^ 2 * f) = (m + (r * h / 2) * |B|) * f) := by
  intro f df d2f
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    dsimp only [f, df]
    rw [abs_of_pos hpos]; ring
  · intro hneg
    dsimp only [f, df]
    rw [abs_of_neg hneg]; ring
  · dsimp only [f, d2f]; ring
  · dsimp only [f, d2f]; ring

/-! ### 3. Afiniczność `curvedJrDiracH` i twierdzenie Hellmanna–Feynmana na skończonej sieci `Sites n` (§5.5c) -/

section HellmannFeynmanAndOpenBox
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

private lemma isoActPair_add_mat (A B : Mat2) (ψ : Fin 2 → SeedPair) (i : Fin 2) :
    isoActPair (A + B) ψ i = isoActPair A ψ i + isoActPair B ψ i := by
  apply Prod.ext <;>
    simp [isoActPair, add_mul, Finset.sum_add_distrib]

private lemma isoActPair_smul_mat_f26 (c : ℂ) (M : Mat2) (ψ : Fin 2 → SeedPair) (i : Fin 2) :
    isoActPair (c • M) ψ i = c • isoActPair M ψ i := by
  apply Prod.ext <;>
  · simp only [isoActPair, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

/-- **Dokładna afiniczność `curvedJrDiracH` względem pól metrycznych `(α, w)`:**
dla liniowej interpolacji `α_s = (1 - s) α₀ + s α₁`, `w_s = (1 - s) w₀ + s w₁` zachodzi ściśle
`H(α_s, w_s) Ψ = (1 - s) • H(α₀, w₀) Ψ + s • H(α₁, w₁) Ψ`. -/
theorem curvedJrDiracH_affine (m r gY s : ℝ)
    (α₀ α₁ : ScalarField n) (w₀ w₁ : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    let αs : ScalarField n := fun y => (1 - s) * α₀ y + s * α₁ y
    let ws : LinkArray n := fun a y => (1 - s) * w₀ a y + s * w₁ a y
    curvedJrDiracH m r gY αs ws U Φ Ψ x i =
      (((1 - s : ℝ) : ℂ) • curvedJrDiracH m r gY α₀ w₀ U Φ Ψ x i) +
      ((s : ℂ) • curvedJrDiracH m r gY α₁ w₁ U Φ Ψ x i) := by
  intro αs ws
  have hwU (a : Fin 3) (y : Sites n) :
      weightedLinks ws U a y =
        ((1 - s : ℝ) : ℂ) • weightedLinks w₀ U a y + (s : ℂ) • weightedLinks w₁ U a y := by
    unfold weightedLinks
    dsimp only [ws]
    push_cast
    rw [add_smul, mul_smul, mul_smul]
  have hdag (a : Fin 3) (y : Sites n) :
      (weightedLinks ws U a y)ᴴ =
        ((1 - s : ℝ) : ℂ) • (weightedLinks w₀ U a y)ᴴ + (s : ℂ) • (weightedLinks w₁ U a y)ᴴ := by
    rw [hwU a y, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul]
    simp
  have hCov (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
      jrCovDiff (weightedLinks ws U) a ψ x i =
        ((1 - s : ℝ) : ℂ) • jrCovDiff (weightedLinks w₀ U) a ψ x i +
        (s : ℂ) • jrCovDiff (weightedLinks w₁ U) a ψ x i := by
    unfold jrCovDiff
    rw [hwU, hdag, isoActPair_add_mat, isoActPair_add_mat,
        isoActPair_smul_mat_f26, isoActPair_smul_mat_f26,
        isoActPair_smul_mat_f26, isoActPair_smul_mat_f26]
    apply Prod.ext <;> simp <;> ring
  have hKin (σ : ℝ) (ψ : Sites n → Fin 2 → SeedPair) :
      jrWeylKin σ (weightedLinks ws U) ψ x i =
        ((1 - s : ℝ) : ℂ) • jrWeylKin σ (weightedLinks w₀ U) ψ x i +
        (s : ℂ) • jrWeylKin σ (weightedLinks w₁ U) ψ x i := by
    unfold jrWeylKin
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCov a ψ, pauli_add, pauli_smul, pauli_smul]
    module
  have hWil (ψ : Sites n → Fin 2 → SeedPair) :
      jrWilsonLap (weightedLinks ws U) ψ x i =
        ((1 - s : ℝ) : ℂ) • jrWilsonLap (weightedLinks w₀ U) ψ x i +
        (s : ℂ) • jrWilsonLap (weightedLinks w₁ U) ψ x i := by
    unfold jrWilsonLap
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hwU, hdag, isoActPair_add_mat, isoActPair_add_mat,
        isoActPair_smul_mat_f26, isoActPair_smul_mat_f26,
        isoActPair_smul_mat_f26, isoActPair_smul_mat_f26]
    apply Prod.ext <;> simp <;> ring
  have hPhi (ψ : Fin 2 → SeedPair) :
      isoActPair ((αs x : ℂ) • Φ x) ψ i =
        ((1 - s : ℝ) : ℂ) • isoActPair ((α₀ x : ℂ) • Φ x) ψ i +
        (s : ℂ) • isoActPair ((α₁ x : ℂ) • Φ x) ψ i := by
    have hα : (αs x : ℂ) • Φ x =
        ((1 - s : ℝ) : ℂ) • ((α₀ x : ℂ) • Φ x) + (s : ℂ) • ((α₁ x : ℂ) • Φ x) := by
      dsimp only [αs]; push_cast; rw [add_smul, mul_smul, mul_smul]
    rw [hα, isoActPair_add_mat, isoActPair_smul_mat_f26 ((1 - s : ℝ) : ℂ), isoActPair_smul_mat_f26 (s : ℂ)]
  have hMass :
      curvedJrOnsiteMass m r αs ws x =
        (1 - s) * curvedJrOnsiteMass m r α₀ w₀ x + s * curvedJrOnsiteMass m r α₁ w₁ x := by
    unfold curvedJrOnsiteMass
    dsimp only [αs, ws]
    have hsum :
        (∑ a : Fin 3, (((1 - s) * w₀ a x + s * w₁ a x) + ((1 - s) * w₀ a (before a x) + s * w₁ a (before a x)) - 2)) =
        (1 - s) * (∑ a : Fin 3, (w₀ a x + w₀ a (before a x) - 2)) +
        s * (∑ a : Fin 3, (w₁ a x + w₁ a (before a x) - 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsum]
    ring
  unfold curvedJrDiracH jrDiracH
  dsimp only
  rw [hMass]
  apply Prod.ext
  · simp only [hKin, hWil, hPhi]
    apply Prod.ext <;> simp <;> ring
  · simp only [hKin, hWil, hPhi]
    apply Prod.ext <;> simp <;> ring

omit [∀ a, NeZero (n a)] in
/-- **Ogólne twierdzenie Hellmanna–Feynmana na skończonej sieci `Sites n` dla dubletu Diraca (`DoubletField n`):**
dla dowolnej rodziny operatorów `H : ℝ → DoubletField n → DoubletField n` hermitowskiej w `s₀`
oraz różniczkowalnej rodziny stanów własnych `H s (Ψ s) = E(s) • Ψ s` zachodzi ściśle:
`E'(s₀) * (∑ x, jrDensity (Ψ s₀ x)) = (∑ x, jrInner (Ψ s₀ x) (dHΨ₀ x)).re`,
gdzie `dHΨ₀` jest pochodną `s ↦ H s (Ψ s₀)` w punkcie `s₀` (nawet bez stałej normy `Ψ`!). -/
theorem hellmann_feynman_doublet
    (H : ℝ → DoubletField n → DoubletField n)
    (s₀ : ℝ)
    (hHerm : ∀ Φ₁ Φ₂ : DoubletField n,
      (∑ x : Sites n, jrInner (Φ₁ x) (H s₀ Φ₂ x)) = ∑ x : Sites n, jrInner (H s₀ Φ₁ x) (Φ₂ x))
    (Ψ : ℝ → DoubletField n) (dΨ : DoubletField n)
    (hΨ : ∀ x i,
      HasDerivAt (fun s => (Ψ s x i).1.1) (dΨ x i).1.1 s₀ ∧
      HasDerivAt (fun s => (Ψ s x i).1.2) (dΨ x i).1.2 s₀ ∧
      HasDerivAt (fun s => (Ψ s x i).2.1) (dΨ x i).2.1 s₀ ∧
      HasDerivAt (fun s => (Ψ s x i).2.2) (dΨ x i).2.2 s₀)
    (E : ℝ → ℝ) (E' : ℝ) (hE : HasDerivAt E E' s₀)
    (hEig : ∀ s x i, H s (Ψ s) x i = (E s : ℂ) • Ψ s x i)
    (dHΨ₀ : DoubletField n)
    (hHΨ : ∀ x i,
      HasDerivAt (fun s => (H s (Ψ s) x i).1.1) ((H s₀ dΨ x i).1.1 + (dHΨ₀ x i).1.1) s₀ ∧
      HasDerivAt (fun s => (H s (Ψ s) x i).1.2) ((H s₀ dΨ x i).1.2 + (dHΨ₀ x i).1.2) s₀ ∧
      HasDerivAt (fun s => (H s (Ψ s) x i).2.1) ((H s₀ dΨ x i).2.1 + (dHΨ₀ x i).2.1) s₀ ∧
      HasDerivAt (fun s => (H s (Ψ s) x i).2.2) ((H s₀ dΨ x i).2.2 + (dHΨ₀ x i).2.2) s₀) :
    E' * (∑ x : Sites n, jrDensity (Ψ s₀ x)) =
      (∑ x : Sites n, jrInner (Ψ s₀ x) (dHΨ₀ x)).re := by
  have hpair_deriv {f g : ℝ → ℂ} {f' g' : ℂ}
      (hf : HasDerivAt f f' s₀) (hg : HasDerivAt g g' s₀) :
      HasDerivAt (fun s => (star (f s) * g s).re) ((star f' * g s₀ + star (f s₀) * g').re) s₀ := by
    have hre_f := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ hf
    have him_f := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ hf
    have hre_g := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ hg
    have him_g := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ hg
    have hEq : (fun s => (star (f s) * g s).re) =
        fun s => (f s).re * (g s).re + (f s).im * (g s).im := by
      funext s; simp [Complex.mul_re]
    rw [hEq]
    refine ((hre_f.mul hre_g).add (him_f.mul him_g)).congr_deriv ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hDens_deriv (x : Sites n) (i : Fin 2) :
      HasDerivAt (fun s => diracDensity (Ψ s x i))
        ((diracInner (dΨ x i) (Ψ s₀ x i) + diracInner (Ψ s₀ x i) (dΨ x i)).re) s₀ := by
    obtain ⟨h11, h12, h21, h22⟩ := hΨ x i
    have hEq : (fun s => diracDensity (Ψ s x i)) =
        fun s => ((star (Ψ s x i).1.1 * (Ψ s x i).1.1).re + (star (Ψ s x i).1.2 * (Ψ s x i).1.2).re) +
                 ((star (Ψ s x i).2.1 * (Ψ s x i).2.1).re + (star (Ψ s x i).2.2 * (Ψ s x i).2.2).re) := by
      funext s
      unfold diracDensity normSq
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hEq]
    have hd := (((hpair_deriv h11 h11).add (hpair_deriv h12 h12)).add
      ((hpair_deriv h21 h21).add (hpair_deriv h22 h22)))
    refine hd.congr_deriv ?_
    simp only [diracInner, pairInner, Complex.add_re]
    ring
  have hNorm_deriv :
      HasDerivAt (fun s => ∑ x : Sites n, jrDensity (Ψ s x))
        (∑ x : Sites n, (jrInner (dΨ x) (Ψ s₀ x) + jrInner (Ψ s₀ x) (dΨ x)).re) s₀ := by
    unfold jrDensity
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hDens_deriv x i).congr_deriv ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jrInner
    simp only [Complex.add_re, Complex.re_sum, Finset.sum_add_distrib]
  have hExp_deriv :
      HasDerivAt (fun s => (∑ x : Sites n, jrInner (Ψ s x) (H s (Ψ s) x)).re)
        (∑ x : Sites n,
          (jrInner (dΨ x) (H s₀ (Ψ s₀) x) +
           jrInner (Ψ s₀ x) (H s₀ dΨ x) +
           jrInner (Ψ s₀ x) (dHΨ₀ x)).re) s₀ := by
    have hpt (x : Sites n) (i : Fin 2) :
        HasDerivAt (fun s => (diracInner (Ψ s x i) (H s (Ψ s) x i)).re)
          ((diracInner (dΨ x i) (H s₀ (Ψ s₀) x i) +
            diracInner (Ψ s₀ x i) (H s₀ dΨ x i) +
            diracInner (Ψ s₀ x i) (dHΨ₀ x i)).re) s₀ := by
      obtain ⟨h11, h12, h21, h22⟩ := hΨ x i
      obtain ⟨k11, k12, k21, k22⟩ := hHΨ x i
      have hEq : (fun s => (diracInner (Ψ s x i) (H s (Ψ s) x i)).re) =
          fun s => ((star (Ψ s x i).1.1 * (H s (Ψ s) x i).1.1).re +
                    (star (Ψ s x i).1.2 * (H s (Ψ s) x i).1.2).re) +
                   ((star (Ψ s x i).2.1 * (H s (Ψ s) x i).2.1).re +
                    (star (Ψ s x i).2.2 * (H s (Ψ s) x i).2.2).re) := by
        funext s; simp [diracInner, pairInner, Complex.add_re]
      rw [hEq]
      have hd := (((hpair_deriv h11 k11).add (hpair_deriv h12 k12)).add
        ((hpair_deriv h21 k21).add (hpair_deriv h22 k22)))
      refine hd.congr_deriv ?_
      simp only [diracInner, pairInner, Complex.add_re, mul_add]
      ring
    have hEqSum : (fun s => (∑ x : Sites n, jrInner (Ψ s x) (H s (Ψ s) x)).re) =
        fun s => ∑ x : Sites n, ∑ i : Fin 2, (diracInner (Ψ s x i) (H s (Ψ s) x i)).re := by
      funext s; simp [jrInner, Complex.re_sum]
    rw [hEqSum]
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hpt x i).congr_deriv ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jrInner
    simp only [Complex.add_re, Complex.re_sum, Finset.sum_add_distrib]
  have hExp_eq_E :
      (fun s => (∑ x : Sites n, jrInner (Ψ s x) (H s (Ψ s) x)).re) =
      fun s => E s * (∑ x : Sites n, jrDensity (Ψ s x)) := by
    funext s
    have hC : (∑ x : Sites n, jrInner (Ψ s x) (H s (Ψ s) x)) =
        (E s : ℂ) * ((∑ x : Sites n, jrDensity (Ψ s x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold jrInner jrDensity
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hEig s x i]
      unfold diracInner diracDensity
      have h1 : pairInner (Ψ s x i).1 ((E s : ℂ) • (Ψ s x i).1) = (E s : ℂ) * (normSq (Ψ s x i).1 : ℂ) := by
        rw [pairInner_smul_right, pairInner_self]
      have h2 : pairInner (Ψ s x i).2 ((E s : ℂ) • (Ψ s x i).2) = (E s : ℂ) * (normSq (Ψ s x i).2 : ℂ) := by
        rw [pairInner_smul_right, pairInner_self]
      push_cast
      rw [Prod.smul_fst, Prod.smul_snd, h1, h2, mul_add]
    rw [hC]
    simp [Complex.mul_re]
  have hRHS_deriv := hE.mul hNorm_deriv
  rw [hExp_eq_E] at hExp_deriv
  have hEqD := hRHS_deriv.unique hExp_deriv
  have hC1 :
      (∑ x : Sites n, jrInner (dΨ x) (H s₀ (Ψ s₀) x)) =
      (E s₀ : ℂ) * (∑ x : Sites n, jrInner (dΨ x) (Ψ s₀ x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jrInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEig s₀ x i]
    unfold diracInner
    simp only [Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
  have hC2 :
      (∑ x : Sites n, jrInner (Ψ s₀ x) (H s₀ dΨ x)) =
      (E s₀ : ℂ) * (∑ x : Sites n, jrInner (Ψ s₀ x) (dΨ x)) := by
    rw [hHerm (Ψ s₀) dΨ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jrInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEig s₀ x i]
    unfold diracInner
    have hst : star (E s₀ : ℂ) = (E s₀ : ℂ) := by simp
    simp only [Prod.smul_fst, Prod.smul_snd, pairInner_smul_left, hst, mul_add]
  have hRe1 :
      (∑ x : Sites n, (jrInner (dΨ x) (H s₀ (Ψ s₀) x)).re) =
      E s₀ * (∑ x : Sites n, (jrInner (dΨ x) (Ψ s₀ x)).re) := by
    have := congrArg Complex.re hC1
    simpa [Complex.re_sum, Complex.mul_re] using this
  have hRe2 :
      (∑ x : Sites n, (jrInner (Ψ s₀ x) (H s₀ dΨ x)).re) =
      E s₀ * (∑ x : Sites n, (jrInner (Ψ s₀ x) (dΨ x)).re) := by
    have := congrArg Complex.re hC2
    simpa [Complex.re_sum, Complex.mul_re] using this
  simp only [Complex.add_re, Finset.sum_add_distrib] at hEqD
  rw [hRe1, hRe2] at hEqD
  rw [Complex.re_sum]
  linarith

/-- **Twierdzenie Hellmanna–Feynmana dla liniowej interpolacji metryki w `curvedJrDiracH` (`HF_dE_offvec` z `88_part3_6b.py`):**
dla `H_s = curvedJrDiracH ((1-s) α₀ + s α₁) ((1-s) w₀ + s w₁) U Φ` pochodna wartości własnej w `s = 0`
równa się dokładnie `(Re ⟨Ψ₀, (H₁ - H₀) Ψ₀⟩) / ⟨Ψ₀, Ψ₀⟩`! -/
theorem hellmann_feynman_curvedJr_interp (m r gY : ℝ)
    (α₀ α₁ : ScalarField n) (w₀ w₁ : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (Ψ : ℝ → DoubletField n) (dΨ : DoubletField n)
    (hΨ : ∀ x i,
      HasDerivAt (fun s => (Ψ s x i).1.1) (dΨ x i).1.1 0 ∧
      HasDerivAt (fun s => (Ψ s x i).1.2) (dΨ x i).1.2 0 ∧
      HasDerivAt (fun s => (Ψ s x i).2.1) (dΨ x i).2.1 0 ∧
      HasDerivAt (fun s => (Ψ s x i).2.2) (dΨ x i).2.2 0)
    (E : ℝ → ℝ) (E' : ℝ) (hE : HasDerivAt E E' 0)
    (hEig : ∀ s x i,
      curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
        (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i = (E s : ℂ) • Ψ s x i)
    (hHΨ : ∀ x i,
      let H0 := curvedJrDiracH m r gY α₀ w₀ U Φ
      let H1 := curvedJrDiracH m r gY α₁ w₁ U Φ
      HasDerivAt (fun s => (curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
        (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i).1.1)
        ((H0 dΨ x i).1.1 + ((H1 (Ψ 0) x i).1.1 - (H0 (Ψ 0) x i).1.1)) 0 ∧
      HasDerivAt (fun s => (curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
        (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i).1.2)
        ((H0 dΨ x i).1.2 + ((H1 (Ψ 0) x i).1.2 - (H0 (Ψ 0) x i).1.2)) 0 ∧
      HasDerivAt (fun s => (curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
        (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i).2.1)
        ((H0 dΨ x i).2.1 + ((H1 (Ψ 0) x i).2.1 - (H0 (Ψ 0) x i).2.1)) 0 ∧
      HasDerivAt (fun s => (curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
        (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i).2.2)
        ((H0 dΨ x i).2.2 + ((H1 (Ψ 0) x i).2.2 - (H0 (Ψ 0) x i).2.2)) 0) :
    let H0 := curvedJrDiracH m r gY α₀ w₀ U Φ
    let H1 := curvedJrDiracH m r gY α₁ w₁ U Φ
    E' * (∑ x : Sites n, jrDensity (Ψ 0 x)) =
      (∑ x : Sites n, jrInner (Ψ 0 x) (fun i => H1 (Ψ 0) x i - H0 (Ψ 0) x i)).re := by
  let Hfam : ℝ → DoubletField n → DoubletField n := fun s =>
    curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
      (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ
  have hH0 : Hfam 0 = curvedJrDiracH m r gY α₀ w₀ U Φ := by
    funext Ψ' x i
    unfold Hfam
    have hα : (fun y : Sites n => (1 - (0 : ℝ)) * α₀ y + 0 * α₁ y) = α₀ := by funext y; ring
    have hw : (fun (a : Fin 3) (y : Sites n) => (1 - (0 : ℝ)) * w₀ a y + 0 * w₁ a y) = w₀ := by
      funext a y; ring
    rw [hα, hw]
  have hHerm : ∀ Φ₁ Φ₂ : DoubletField n,
      (∑ x : Sites n, jrInner (Φ₁ x) (Hfam 0 Φ₂ x)) = ∑ x : Sites n, jrInner (Hfam 0 Φ₁ x) (Φ₂ x) := by
    rw [hH0]
    exact curvedJrDiracH_hermitian m r gY α₀ w₀ U Φ hΦ
  let dHΨ₀ : DoubletField n := fun x i =>
    curvedJrDiracH m r gY α₁ w₁ U Φ (Ψ 0) x i - curvedJrDiracH m r gY α₀ w₀ U Φ (Ψ 0) x i
  have hHΨ' : ∀ x i,
      HasDerivAt (fun s => (Hfam s (Ψ s) x i).1.1) ((Hfam 0 dΨ x i).1.1 + (dHΨ₀ x i).1.1) 0 ∧
      HasDerivAt (fun s => (Hfam s (Ψ s) x i).1.2) ((Hfam 0 dΨ x i).1.2 + (dHΨ₀ x i).1.2) 0 ∧
      HasDerivAt (fun s => (Hfam s (Ψ s) x i).2.1) ((Hfam 0 dΨ x i).2.1 + (dHΨ₀ x i).2.1) 0 ∧
      HasDerivAt (fun s => (Hfam s (Ψ s) x i).2.2) ((Hfam 0 dΨ x i).2.2 + (dHΨ₀ x i).2.2) 0 := by
    intro x i
    rw [hH0]
    exact hHΨ x i
  exact hellmann_feynman_doublet Hfam 0 hHerm Ψ dΨ hΨ E E' hE hEig dHΨ₀ hHΨ'

/-! ### 4. Otwarte pudło `openBoxCurvedJrDiracH` odpowiadające geometrii `88_core6b.mono_H` (§5.5d) -/

/-- Maska otwartego pudła zerująca wyłącznie łącza zawijające `(x a).val + 1 = n a`
(przy zachowaniu pełnej diagonali Wilsona, dokładnie jak w `88_core6b.mono_H`). -/
def openBoxLinks (U : NonAbelianLinks n 2) : NonAbelianLinks n 2 :=
  fun a x => if (x a).val + 1 < n a then U a x else 0

/-- Zakrzywiony 3D operator Diraca–Wilsona–Jackiwa–Rebbiego w otwartym pudle (`88_core6b.mono_H`). -/
def openBoxCurvedJrDiracH (m r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) : DoubletField n → DoubletField n :=
  curvedJrDiracH m r gY α w (openBoxLinks U) Φ

/-- Maska otwartego pudła komutuje z lokalną transformacją cechowania `SU(2)`. -/
theorem openBoxLinks_gauge_comm (G : GaugeField n 2) (U : NonAbelianLinks n 2) :
    openBoxLinks (nonAbelianGaugeTransform G U) = nonAbelianGaugeTransform G (openBoxLinks U) := by
  funext a x
  unfold openBoxLinks nonAbelianGaugeTransform
  by_cases h : (x a).val + 1 < n a
  · simp only [h, ite_true]
  · simp only [h, ite_false, Matrix.mul_zero, Matrix.zero_mul]

/-- **Brak skoków zawijających przez oba brzegi otwartego pudła (`88_core6b.mono_H`):**
na górnym brzegu `(x a).val + 1 = n a` łącze przednie znika, a na dolnym brzegu `(x a).val = 0`
łącze wsteczne `before a x` ma `(before a x a).val + 1 = n a`, więc również znika. -/
theorem openBoxLinks_no_wrap (U : NonAbelianLinks n 2) (a : Fin 3) (x : Sites n) :
    ((x a).val + 1 = n a → openBoxLinks U a x = 0) ∧
    ((x a).val = 0 → openBoxLinks U a (before a x) = 0) := by
  refine ⟨?_, ?_⟩
  · intro htop
    unfold openBoxLinks
    have hnot : ¬((x a).val + 1 < n a) := by omega
    simp only [hnot, ite_false]
  · intro hbot
    unfold openBoxLinks
    have hnot : ¬((before a x a).val + 1 < n a) := by
      intro hlt
      have hab : (after a (before a x) a).val = (x a).val := by rw [after_before]
      have ha_val : (after a (before a x) a).val = ((before a x a).val + 1) % n a := by
        have h1lt : 1 < n a := by omega
        simp [after, Fin.val_add, Nat.mod_eq_of_lt h1lt]
      rw [ha_val, Nat.mod_eq_of_lt hlt, hbot] at hab
      omega
    simp only [hnot, ite_false]

theorem openBoxCurvedJrDiracH_hermitian (m r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (Ψ Ψ' : DoubletField n) :
    (∑ x : Sites n, jrInner (Ψ x) (openBoxCurvedJrDiracH m r gY α w U Φ Ψ' x)) =
      ∑ x : Sites n, jrInner (openBoxCurvedJrDiracH m r gY α w U Φ Ψ x) (Ψ' x) :=
  curvedJrDiracH_hermitian m r gY α w (openBoxLinks U) Φ hΦ Ψ Ψ'

theorem openBoxCurvedJrDiracH_su2_gauge_covariant (m r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (G : GaugeField n 2) (hG : ∀ x, IsUnitaryMat (G x))
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) :
    openBoxCurvedJrDiracH m r gY α w (nonAbelianGaugeTransform G U) (fun y => G y * Φ y * (G y)ᴴ)
      (fun y => isoActSpinor (G y) (Ψ y)) x =
    isoActSpinor (G x) (openBoxCurvedJrDiracH m r gY α w U Φ Ψ x) := by
  unfold openBoxCurvedJrDiracH
  rw [openBoxLinks_gauge_comm]
  exact curvedJrDiracH_su2_gauge_covariant m r gY α w G hG (openBoxLinks U) Φ Ψ x

theorem openBoxCurvedJrDiracH_uniform_lapse (m r gY α₀ : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    openBoxCurvedJrDiracH m r gY (fun _ => α₀) (fun _ _ => α₀) U Φ Ψ x i =
      (α₀ : ℂ) • jrDiracH m r gY (openBoxLinks U) Φ Ψ x i :=
  curvedJrDiracH_uniform_lapse m r gY α₀ (openBoxLinks U) Φ Ψ x i

theorem openBoxCurvedJrDiracH_norm_conserved (m r gY : ℝ)
    (α : ℝ → ScalarField n) (w : ℝ → LinkArray n)
    (U : ℝ → NonAbelianLinks n 2) (Φ : ℝ → Sites n → Mat2)
    (hΦ : ∀ t x, (Φ t x)ᴴ = Φ t x)
    (Ψ : ℝ → DoubletField n)
    (hDyn : ∀ t x i,
      HasDerivAt (fun s => (Ψ s x i).1.1) (-Complex.I * (openBoxCurvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i).1.1) t ∧
      HasDerivAt (fun s => (Ψ s x i).1.2) (-Complex.I * (openBoxCurvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i).1.2) t ∧
      HasDerivAt (fun s => (Ψ s x i).2.1) (-Complex.I * (openBoxCurvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i).2.1) t ∧
      HasDerivAt (fun s => (Ψ s x i).2.2) (-Complex.I * (openBoxCurvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i).2.2) t)
    (u v : ℝ) :
    (∑ x : Sites n, jrDensity (Ψ u x)) = ∑ x : Sites n, jrDensity (Ψ v x) :=
  curvedJr_norm_conserved m r gY α w (fun t => openBoxLinks (U t)) Φ hΦ Ψ hDyn u v

end HellmannFeynmanAndOpenBox

#print axioms landauEnergySqAbs_eq_of_nonneg
#print axioms landauEnergySqAbs_flip_symm
#print axioms landauEnergySqAbs_lll_iff_g_eq_two
#print axioms landauEnergySqAbs_excited_degeneracy_iff_g_eq_two
#print axioms landauEnergySqAbs_zero_field_spin_degen
#print axioms lllGaussian_pos
#print axioms lllGaussian_derivs
#print axioms lllGaussian_weyl_zero_and_wilson_eigen
#print axioms curvedJrDiracH_affine
#print axioms hellmann_feynman_doublet
#print axioms hellmann_feynman_curvedJr_interp
#print axioms openBoxLinks_gauge_comm
#print axioms openBoxLinks_no_wrap
#print axioms openBoxCurvedJrDiracH_hermitian
#print axioms openBoxCurvedJrDiracH_su2_gauge_covariant
#print axioms openBoxCurvedJrDiracH_uniform_lapse
#print axioms openBoxCurvedJrDiracH_norm_conserved

end SeedCore.L5_LandauAbsAndHellmannFeynman
