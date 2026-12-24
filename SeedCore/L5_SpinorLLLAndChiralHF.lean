import SeedCore.L5_LandauAbsAndHellmannFeynman

/-!
# SeedCore.L5_SpinorLLLAndChiralHF — 4-składnikowy spinor LLL Diraca+Wilsona, automatyczny Hellmann–Feynman (metryka i masa `E' = -⟨α⟩_mode`) oraz twierdzenie chiralne o zerowaniu Zeemana

Fala 27 — domyka wprost wszystkie trzy punkty otwarte §5.5(a)–(c) z `94_RAPORT_FALA26_LANDAU_ABS_HF_OPENBOX.txt`
oraz formalizuje twierdzenie chiralne z §4.1 raportu Etapu 6B (`89_RAPORT_6B_MAGNETISM_REDSHIFT.md`):

1. **Prawdziwy 4-składnikowy spinor LLL ciągłego operatora Diraca + człon Wilsona (§5.5a raportu 94):**
   - `lllWeylPair B x : SeedPair` oraz `lllDiracSpinor B x : DiracSpinor := (lllWeylPair B x, lllWeylPair B x)`.
   - `contWeylLandauOp` (`σ_x(-i ∂_x) + σ_y(-B x)` w cechowaniu Landaua `A_x = 0, A_y = B x, k_y = k_z = 0`)
     oraz `contDiracWilsonLandauOp` (`α·π + β(m + (r h / 2)(-∂_x² + B² x²))` w bazie Weyla `L4`).
   - `lllDiracSpinor_derivs`: ścisłe 1. i 2. pochodne `HasDerivAt` wszystkich 4 składowych zespolonych `lllDiracSpinor B`.
   - `lllDiracSpinor_spin_eigen`: ścisła polaryzacja spinu `sigmaZDirac (lllDiracSpinor B x) = (sign B) • lllDiracSpinor B x`.
   - `lllDiracSpinor_diracWilson_eigen`: dla DOWOLNEGO `B ≠ 0` i każdego `x : ℝ` spinor `lllDiracSpinor B`
     zeruje operator kinetyczny Weyla i jest DOKŁADNYM 4-składnikowym stanem własnym ciągłego operatora
     Diraca + człon Wilsona z wartością własną `m + (r * h / 2) * |B|`.
2. **Automatyczny Hellmann–Feynman dla `curvedJrDiracH` bez hipotezy `hHΨ` (§5.5b raportu 94):**
   - `curvedJrDiracH_hasDerivAt`: automatyczne różniczkowanie `s ↦ curvedJrDiracH m r gY α w U Φ (Ψ s)`
     wyprowadzone wprost z liniowości operatora w `Ψ` i `hΨ`.
   - `hellmann_feynman_curvedJr_interp_auto`: pełne twierdzenie Hellmanna–Feynmana dla interpolacji metryki
     `H_s = curvedJrDiracH ((1-s) α₀ + s α₁) ((1-s) w₀ + s w₁)` BEZ założenia `hHΨ` (wyprowadzonego w dowodzie
     z `curvedJrDiracH_affine` + `curvedJrDiracH_hasDerivAt`).
3. **Hellmann–Feynman po masie `m_bare` i chiralne przesunięcie ku czerwieni (§5.5c, Raport 89 Część III):**
   - `betaAct ψ i := ((ψ i).2, (ψ i).1)` (operator macierzy `β` w bazie Weyla na `IsoSpinor`).
   - `curvedJrDiracH_mass_shift`: `H(m) Ψ = H(m₀) Ψ + ((m - m₀) α x) • betaAct (Ψ x)`.
   - `hellmann_feynman_curvedJr_mass`: `E'(m₀) * ∑ jrDensity (Ψ m₀) = (∑ x, α x * jrInner (Ψ m₀) (betaAct (Ψ m₀))).re`
     (bez hipotezy `hHΨ`).
   - `hellmann_feynman_curvedJr_mass_chiral`: dla modu chiralnego `betaAct (Ψ m₀) = -Ψ m₀` zachodzi ściśle
     `E'(m₀) * ∑ jrDensity (Ψ m₀) = -∑ x, α x * jrDensity (Ψ m₀)` (tzn. `E'(m₀) = -⟨α⟩_mode`, wyjaśniając wynik
     `R_clean = 0,89963` vs `⟨α⟩_mode = 0,89955` z Raportu 89 Część III).
4. **Twierdzenie chiralne o zerowaniu efektu Zeemana (`chiral_zeeman_no_go`, Raport 89 §4.1):**
   - `betaAct_involutive`, `betaAct_hermitian`.
   - `chiral_zeeman_no_go`: dla każdego operatora `V` antykomutującego z `betaAct` oraz dowolnych dwóch stanów
     `Ψ₁, Ψ₂` tej samej chiralności `s` (`s² = 1`) element macierzowy znika tożsamościowo: `∑ x, jrInner (Ψ₁ x) (V Ψ₂ x) = 0`.
   - `kinetic_perturbation_anticomm_betaAct`: każde zaburzenie kinetyczne postaci `(K ψ_L, -K ψ_R)` (jak `-q_ext α · A_ext`
     z Części II Etapu 6B) antykomutuje z `betaAct`, więc ma dokładnie zerowy element macierzowy między modami tej samej chiralności.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_SpinorLLLAndChiralHF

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
open SeedCore.L5_LandauAbsAndHellmannFeynman
open scoped BigOperators

/-! ### 1. 4-składnikowy spinor LLL ciągłego operatora Diraca + człon Wilsona (§5.5a) -/

/-- 2-składnikowy spinor Weyla stanu LLL o polaryzacji `s = sign B`:
`(exp(-|B| x²/2), 0)` dla `B > 0` oraz `(0, exp(-|B| x²/2))` dla `B ≤ 0`. -/
def lllWeylPair (B x : ℝ) : SeedPair :=
  if 0 < B then ((lllGaussian B x : ℂ), 0) else (0, (lllGaussian B x : ℂ))

/-- 1. pochodna 2-spinora `lllWeylPair B` po `x`. -/
def lllWeylPairDeriv (B x : ℝ) : SeedPair :=
  if 0 < B then (((-|B| * x * lllGaussian B x : ℝ) : ℂ), 0)
  else (0, ((-|B| * x * lllGaussian B x : ℝ) : ℂ))

/-- 2. pochodna 2-spinora `lllWeylPair B` po `x`. -/
def lllWeylPairDeriv2 (B x : ℝ) : SeedPair :=
  if 0 < B then ((((B ^ 2 * x ^ 2 - |B|) * lllGaussian B x : ℝ) : ℂ), 0)
  else (0, (((B ^ 2 * x ^ 2 - |B|) * lllGaussian B x : ℝ) : ℂ))

/-- 4-składnikowy spinor Diraca (w bazie Weyla `L4`) stanu LLL dodatniej energii: `(χ, χ)`. -/
def lllDiracSpinor (B x : ℝ) : DiracSpinor :=
  (lllWeylPair B x, lllWeylPair B x)

def lllDiracSpinorDeriv (B x : ℝ) : DiracSpinor :=
  (lllWeylPairDeriv B x, lllWeylPairDeriv B x)

def lllDiracSpinorDeriv2 (B x : ℝ) : DiracSpinor :=
  (lllWeylPairDeriv2 B x, lllWeylPairDeriv2 B x)

/-- Operator spinu `Σ_z = diag(σ_z, σ_z)` na 4-składnikowym spinorze Diraca. -/
def sigmaZDirac (ψ : DiracSpinor) : DiracSpinor :=
  (pauli 2 ψ.1, pauli 2 ψ.2)

/-- Ciągły operator kinetyczny Weyla w cechowaniu Landaua `A_x = 0, A_y = B x, k_y = k_z = 0`:
`σ · π = σ_x (-i ∂_x) + σ_y (-B x)`. -/
def contWeylLandauOp (B x : ℝ) (u du : SeedPair) : SeedPair :=
  (-Complex.I) • pauli 0 du + ((-(B * x : ℝ) : ℂ) • pauli 1 u)

/-- Ciągły 4-składnikowy operator Diraca z członem Wilsona w bazie Weyla `L4`:
`H_W = α · π + β (m + (r h / 2)(-∂_x² + B² x²))`. -/
def contDiracWilsonLandauOp (m r h B x : ℝ) (ψ dψ d2ψ : DiracSpinor) : DiracSpinor :=
  let wil (u d2u : SeedPair) : SeedPair :=
    (m : ℂ) • u + ((r * h / 2 : ℝ) : ℂ) • (-d2u + ((B ^ 2 * x ^ 2 : ℝ) : ℂ) • u)
  (contWeylLandauOp B x ψ.1 dψ.1 + wil ψ.2 d2ψ.2,
   -(contWeylLandauOp B x ψ.2 dψ.2) + wil ψ.1 d2ψ.1)

theorem lllDiracSpinor_ne_zero (B x : ℝ) : lllDiracSpinor B x ≠ (0, 0) := by
  intro h
  have h1 := congrArg Prod.fst h
  unfold lllDiracSpinor lllWeylPair at h1
  by_cases hpos : 0 < B
  · simp only [hpos, ite_true] at h1
    have h11 := congrArg Prod.fst h1
    have hne : (lllGaussian B x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lllGaussian_pos B x).ne'
    exact hne h11
  · simp only [hpos, ite_false] at h1
    have h12 := congrArg Prod.snd h1
    have hne : (lllGaussian B x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lllGaussian_pos B x).ne'
    exact hne h12

/-- **Ścisłe 1. i 2. pochodne `HasDerivAt` wszystkich 4 składowych 4-spinora `lllDiracSpinor B`:**
wiąże `lllDiracSpinorDeriv` i `lllDiracSpinorDeriv2` bezpośrednio z rachunkiem różniczkowym. -/
theorem lllDiracSpinor_derivs (B x : ℝ) :
    (HasDerivAt (fun t => (lllDiracSpinor B t).1.1) (lllDiracSpinorDeriv B x).1.1 x ∧
     HasDerivAt (fun t => (lllDiracSpinor B t).1.2) (lllDiracSpinorDeriv B x).1.2 x ∧
     HasDerivAt (fun t => (lllDiracSpinor B t).2.1) (lllDiracSpinorDeriv B x).2.1 x ∧
     HasDerivAt (fun t => (lllDiracSpinor B t).2.2) (lllDiracSpinorDeriv B x).2.2 x) ∧
    (HasDerivAt (fun t => (lllDiracSpinorDeriv B t).1.1) (lllDiracSpinorDeriv2 B x).1.1 x ∧
     HasDerivAt (fun t => (lllDiracSpinorDeriv B t).1.2) (lllDiracSpinorDeriv2 B x).1.2 x ∧
     HasDerivAt (fun t => (lllDiracSpinorDeriv B t).2.1) (lllDiracSpinorDeriv2 B x).2.1 x ∧
     HasDerivAt (fun t => (lllDiracSpinorDeriv B t).2.2) (lllDiracSpinorDeriv2 B x).2.2 x) := by
  obtain ⟨hd1, hd2⟩ := lllGaussian_derivs B x
  have hc1 : HasDerivAt (fun t => (lllGaussian B t : ℂ)) (((-|B| * x * lllGaussian B x : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd1
  have hc2 : HasDerivAt (fun t => ((-|B| * t * lllGaussian B t : ℝ) : ℂ))
      ((((B ^ 2 * x ^ 2 - |B|) * lllGaussian B x : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd2
  by_cases hpos : 0 < B
  · unfold lllDiracSpinor lllDiracSpinorDeriv lllDiracSpinorDeriv2
      lllWeylPair lllWeylPairDeriv lllWeylPairDeriv2
    simp only [hpos, ite_true]
    exact ⟨⟨hc1, hasDerivAt_const x 0, hc1, hasDerivAt_const x 0⟩,
           ⟨hc2, hasDerivAt_const x 0, hc2, hasDerivAt_const x 0⟩⟩
  · unfold lllDiracSpinor lllDiracSpinorDeriv lllDiracSpinorDeriv2
      lllWeylPair lllWeylPairDeriv lllWeylPairDeriv2
    simp only [hpos, ite_false]
    exact ⟨⟨hasDerivAt_const x 0, hc1, hasDerivAt_const x 0, hc1⟩,
           ⟨hasDerivAt_const x 0, hc2, hasDerivAt_const x 0, hc2⟩⟩

/-- **Polaryzacja spinu 4-spinora LLL:** `Σ_z (lllDiracSpinor B x) = (sign B) • lllDiracSpinor B x`. -/
theorem lllDiracSpinor_spin_eigen (B x : ℝ) :
    sigmaZDirac (lllDiracSpinor B x) =
      (if 0 < B then (1 : ℂ) else -1) • lllDiracSpinor B x := by
  unfold sigmaZDirac lllDiracSpinor lllWeylPair pauli linearStep
  by_cases hpos : 0 < B
  · simp only [hpos, ite_true]
    apply Prod.ext <;> apply Prod.ext <;> simp
  · simp only [hpos, ite_false]
    apply Prod.ext <;> apply Prod.ext <;> simp

/-- **Prawdziwy 4-składnikowy stan własny LLL ciągłego operatora Diraca + człon Wilsona (§5.5a raportu 94):**
dla dowolnego `B ≠ 0` i każdego `x : ℝ`:
(1) 2-spinor `lllWeylPair B` zeruje operator kinetyczny Weyla `σ · π = 0`,
(2) 4-spinor `lllDiracSpinor B` spełnia dokładne równanie własne
    `contDiracWilsonLandauOp m r h B x (Ψ) (∂Ψ) (∂²Ψ) = (m + (r h / 2) |B|) • Ψ`. -/
theorem lllDiracSpinor_diracWilson_eigen (m r h : ℝ) {B : ℝ} (hB : B ≠ 0) (x : ℝ) :
    contWeylLandauOp B x (lllWeylPair B x) (lllWeylPairDeriv B x) = 0 ∧
    contDiracWilsonLandauOp m r h B x
        (lllDiracSpinor B x) (lllDiracSpinorDeriv B x) (lllDiracSpinorDeriv2 B x) =
      ((m + (r * h / 2) * |B| : ℝ) : ℂ) • lllDiracSpinor B x := by
  have hweyl : contWeylLandauOp B x (lllWeylPair B x) (lllWeylPairDeriv B x) = 0 := by
    unfold contWeylLandauOp lllWeylPair lllWeylPairDeriv pauli linearStep
    by_cases hpos : 0 < B
    · simp only [hpos, ite_true]
      rw [abs_of_pos hpos]
      apply Prod.ext <;> simp; ring
    · have hneg : B < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hB
      simp only [hpos, ite_false]
      rw [abs_of_neg hneg]
      apply Prod.ext <;> simp; ring
  have hosc :
      -(lllWeylPairDeriv2 B x) + ((B ^ 2 * x ^ 2 : ℝ) : ℂ) • lllWeylPair B x =
        ((|B| : ℝ) : ℂ) • lllWeylPair B x := by
    unfold lllWeylPair lllWeylPairDeriv2
    by_cases hpos : 0 < B
    · simp only [hpos, ite_true]
      apply Prod.ext <;> simp; ring
    · simp only [hpos, ite_false]
      apply Prod.ext <;> simp; ring
  refine ⟨hweyl, ?_⟩
  unfold contDiracWilsonLandauOp lllDiracSpinor lllDiracSpinorDeriv lllDiracSpinorDeriv2
  dsimp only
  rw [hweyl, hosc, neg_zero, zero_add]
  have hc : ((m : ℂ) + ((r * h / 2 : ℝ) : ℂ) * ((|B| : ℝ) : ℂ)) = ((m + (r * h / 2) * |B| : ℝ) : ℂ) := by
    push_cast; ring
  rw [smul_smul, ← add_smul, hc]
  rfl

/-! ### 2. Automatyczne różniczkowanie `curvedJrDiracH` i Hellmann–Feynman bez hipotezy `hHΨ` (§5.5b) -/

/-- Działanie macierzy chiralnej `β = [[0, I], [I, 0]]` w bazie Weyla na `IsoSpinor`: `β (ψ_L, ψ_R) = (ψ_R, ψ_L)`. -/
def betaAct (ψ : IsoSpinor) : IsoSpinor :=
  fun i => ((ψ i).2, (ψ i).1)

theorem betaAct_involutive (ψ : IsoSpinor) : betaAct (betaAct ψ) = ψ := by
  funext i; rfl

theorem betaAct_hermitian (ψ φ : IsoSpinor) :
    jrInner ψ (betaAct φ) = jrInner (betaAct ψ) φ := by
  unfold jrInner diracInner betaAct
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma hasPairDeriv_isoActPair (M : Mat2) (ψ : ℝ → Fin 2 → SeedPair) (dψ : Fin 2 → SeedPair)
    (s₀ : ℝ)
    (hψ : ∀ j, HasDerivAt (fun s => (ψ s j).1) (dψ j).1 s₀ ∧
               HasDerivAt (fun s => (ψ s j).2) (dψ j).2 s₀) (i : Fin 2) :
    HasDerivAt (fun s => (isoActPair M (ψ s) i).1) (isoActPair M dψ i).1 s₀ ∧
    HasDerivAt (fun s => (isoActPair M (ψ s) i).2) (isoActPair M dψ i).2 s₀ := by
  unfold isoActPair
  exact ⟨HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hψ j).1.const_mul (M i j),
         HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hψ j).2.const_mul (M i j)⟩

private lemma hasPairDeriv_pauli (a : Fin 3) (u : ℝ → SeedPair) (du : SeedPair) (s₀ : ℝ)
    (hu : HasDerivAt (fun s => (u s).1) du.1 s₀ ∧ HasDerivAt (fun s => (u s).2) du.2 s₀) :
    HasDerivAt (fun s => (pauli a (u s)).1) (pauli a du).1 s₀ ∧
    HasDerivAt (fun s => (pauli a (u s)).2) (pauli a du).2 s₀ := by
  fin_cases a
  · unfold pauli linearStep
    refine ⟨?_, ?_⟩
    · simpa using hu.2
    · simpa using hu.1
  · unfold pauli linearStep
    refine ⟨?_, ?_⟩
    · simpa using hu.2.const_mul (-Complex.I)
    · simpa using hu.1.const_mul Complex.I
  · unfold pauli linearStep
    refine ⟨?_, ?_⟩
    · simpa using hu.1
    · simpa using hu.2.fun_neg

section AutoHFAndChiralNoGo
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Warunek różniczkowalności rodziny pól dubletowych `Ψ : ℝ → DoubletField n` w punkcie `s₀` z pochodną `dΨ`. -/
def HasDoubletDerivAt (Ψ : ℝ → DoubletField n) (dΨ : DoubletField n) (s₀ : ℝ) : Prop :=
  ∀ x i,
    HasDerivAt (fun s => (Ψ s x i).1.1) (dΨ x i).1.1 s₀ ∧
    HasDerivAt (fun s => (Ψ s x i).1.2) (dΨ x i).1.2 s₀ ∧
    HasDerivAt (fun s => (Ψ s x i).2.1) (dΨ x i).2.1 s₀ ∧
    HasDerivAt (fun s => (Ψ s x i).2.2) (dΨ x i).2.2 s₀

/-- **Automatyczne różniczkowanie `s ↦ curvedJrDiracH m r gY α w U Φ (Ψ s)` przy ustalonym operatorze:**
każda składowa `curvedJrDiracH` jest liniowa w `Ψ`, więc z `HasDoubletDerivAt Ψ dΨ s₀` wynika
wprost `HasDoubletDerivAt (fun s => curvedJrDiracH m r gY α w U Φ (Ψ s)) (curvedJrDiracH m r gY α w U Φ dΨ) s₀`. -/
theorem curvedJrDiracH_hasDerivAt (m r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : ℝ → DoubletField n) (dΨ : DoubletField n) (s₀ : ℝ)
    (hΨ : HasDoubletDerivAt Ψ dΨ s₀) :
    HasDoubletDerivAt (fun s => curvedJrDiracH m r gY α w U Φ (Ψ s))
      (curvedJrDiracH m r gY α w U Φ dΨ) s₀ := by
  have hPairL (y : Sites n) (j : Fin 2) :
      HasDerivAt (fun s => (Ψ s y j).1.1) (dΨ y j).1.1 s₀ ∧
      HasDerivAt (fun s => (Ψ s y j).1.2) (dΨ y j).1.2 s₀ :=
    ⟨(hΨ y j).1, (hΨ y j).2.1⟩
  have hPairR (y : Sites n) (j : Fin 2) :
      HasDerivAt (fun s => (Ψ s y j).2.1) (dΨ y j).2.1 s₀ ∧
      HasDerivAt (fun s => (Ψ s y j).2.2) (dΨ y j).2.2 s₀ :=
    ⟨(hΨ y j).2.2.1, (hΨ y j).2.2.2⟩
  have hCov (U' : NonAbelianLinks n 2) (a : Fin 3)
      (ψ : ℝ → Sites n → Fin 2 → SeedPair) (dψ : Sites n → Fin 2 → SeedPair)
      (hψ : ∀ y j, HasDerivAt (fun s => (ψ s y j).1) (dψ y j).1 s₀ ∧
                   HasDerivAt (fun s => (ψ s y j).2) (dψ y j).2 s₀) (x : Sites n) (i : Fin 2) :
      HasDerivAt (fun s => (jrCovDiff U' a (ψ s) x i).1) (jrCovDiff U' a dψ x i).1 s₀ ∧
      HasDerivAt (fun s => (jrCovDiff U' a (ψ s) x i).2) (jrCovDiff U' a dψ x i).2 s₀ := by
    have hf := hasPairDeriv_isoActPair (U' a x) (fun s => ψ s (after a x)) (dψ (after a x)) s₀ (hψ (after a x)) i
    have hb := hasPairDeriv_isoActPair (U' a (before a x))ᴴ (fun s => ψ s (before a x)) (dψ (before a x)) s₀ (hψ (before a x)) i
    unfold jrCovDiff
    exact ⟨(hf.1.sub hb.1).const_mul (1 / 2 : ℂ), (hf.2.sub hb.2).const_mul (1 / 2 : ℂ)⟩
  have hKin (σ : ℝ) (U' : NonAbelianLinks n 2)
      (ψ : ℝ → Sites n → Fin 2 → SeedPair) (dψ : Sites n → Fin 2 → SeedPair)
      (hψ : ∀ y j, HasDerivAt (fun s => (ψ s y j).1) (dψ y j).1 s₀ ∧
                   HasDerivAt (fun s => (ψ s y j).2) (dψ y j).2 s₀) (x : Sites n) (i : Fin 2) :
      HasDerivAt (fun s => (jrWeylKin σ U' (ψ s) x i).1) (jrWeylKin σ U' dψ x i).1 s₀ ∧
      HasDerivAt (fun s => (jrWeylKin σ U' (ψ s) x i).2) (jrWeylKin σ U' dψ x i).2 s₀ := by
    unfold jrWeylKin
    have hterm (a : Fin 3) :
        HasDerivAt (fun s => ((-(σ : ℂ) * Complex.I) • pauli a (jrCovDiff U' a (ψ s) x i)).1)
          (((-(σ : ℂ) * Complex.I) • pauli a (jrCovDiff U' a dψ x i)).1) s₀ ∧
        HasDerivAt (fun s => ((-(σ : ℂ) * Complex.I) • pauli a (jrCovDiff U' a (ψ s) x i)).2)
          (((-(σ : ℂ) * Complex.I) • pauli a (jrCovDiff U' a dψ x i)).2) s₀ := by
      have hp := hasPairDeriv_pauli a (fun s => jrCovDiff U' a (ψ s) x i) (jrCovDiff U' a dψ x i) s₀
        (hCov U' a ψ dψ hψ x i)
      exact ⟨hp.1.const_mul _, hp.2.const_mul _⟩
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hterm a).1
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hterm a).2
    simpa only [Prod.fst_sum, Prod.snd_sum] using And.intro h1 h2
  have hWil (U' : NonAbelianLinks n 2)
      (ψ : ℝ → Sites n → Fin 2 → SeedPair) (dψ : Sites n → Fin 2 → SeedPair)
      (hψ : ∀ y j, HasDerivAt (fun s => (ψ s y j).1) (dψ y j).1 s₀ ∧
                   HasDerivAt (fun s => (ψ s y j).2) (dψ y j).2 s₀) (x : Sites n) (i : Fin 2) :
      HasDerivAt (fun s => (jrWilsonLap U' (ψ s) x i).1) (jrWilsonLap U' dψ x i).1 s₀ ∧
      HasDerivAt (fun s => (jrWilsonLap U' (ψ s) x i).2) (jrWilsonLap U' dψ x i).2 s₀ := by
    unfold jrWilsonLap
    have hterm (a : Fin 3) :
        HasDerivAt (fun s => (((2 : ℂ) • ψ s x i - isoActPair (U' a x) (ψ s (after a x)) i -
            isoActPair (U' a (before a x))ᴴ (ψ s (before a x)) i)).1)
          (((2 : ℂ) • dψ x i - isoActPair (U' a x) (dψ (after a x)) i -
            isoActPair (U' a (before a x))ᴴ (dψ (before a x)) i).1) s₀ ∧
        HasDerivAt (fun s => (((2 : ℂ) • ψ s x i - isoActPair (U' a x) (ψ s (after a x)) i -
            isoActPair (U' a (before a x))ᴴ (ψ s (before a x)) i)).2)
          (((2 : ℂ) • dψ x i - isoActPair (U' a x) (dψ (after a x)) i -
            isoActPair (U' a (before a x))ᴴ (dψ (before a x)) i).2) s₀ := by
      have hf := hasPairDeriv_isoActPair (U' a x) (fun s => ψ s (after a x)) (dψ (after a x)) s₀ (hψ (after a x)) i
      have hb := hasPairDeriv_isoActPair (U' a (before a x))ᴴ (fun s => ψ s (before a x)) (dψ (before a x)) s₀ (hψ (before a x)) i
      exact ⟨(((hψ x i).1.const_mul 2).sub hf.1).sub hb.1,
             (((hψ x i).2.const_mul 2).sub hf.2).sub hb.2⟩
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hterm a).1
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hterm a).2
    simpa only [Prod.fst_sum, Prod.snd_sum] using And.intro h1 h2
  intro x i
  have hKL := hKin 1 (weightedLinks w U) (fun s y j => (Ψ s y j).1) (fun y j => (dΨ y j).1) hPairL x i
  have hKR := hKin (-1) (weightedLinks w U) (fun s y j => (Ψ s y j).2) (fun y j => (dΨ y j).2) hPairR x i
  have hWL := hWil (weightedLinks w U) (fun s y j => (Ψ s y j).1) (fun y j => (dΨ y j).1) hPairL x i
  have hWR := hWil (weightedLinks w U) (fun s y j => (Ψ s y j).2) (fun y j => (dΨ y j).2) hPairR x i
  have hPL := hasPairDeriv_isoActPair ((α x : ℂ) • Φ x) (fun s j => (Ψ s x j).1) (fun j => (dΨ x j).1) s₀ (hPairL x) i
  have hPR := hasPairDeriv_isoActPair ((α x : ℂ) • Φ x) (fun s j => (Ψ s x j).2) (fun j => (dΨ x j).2) s₀ (hPairR x) i
  unfold curvedJrDiracH jrDiracH
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((hKL.1.add ((hPairR x i).1.const_mul _)).add (hWR.1.const_mul _)).add (hPR.1.const_mul _)).add ((hPairR x i).1.const_mul _)
  · exact (((hKL.2.add ((hPairR x i).2.const_mul _)).add (hWR.2.const_mul _)).add (hPR.2.const_mul _)).add ((hPairR x i).2.const_mul _)
  · exact (((hKR.1.add ((hPairL x i).1.const_mul _)).add (hWL.1.const_mul _)).add (hPL.1.const_mul _)).add ((hPairL x i).1.const_mul _)
  · exact (((hKR.2.add ((hPairL x i).2.const_mul _)).add (hWL.2.const_mul _)).add (hPL.2.const_mul _)).add ((hPairL x i).2.const_mul _)

/-- **Twierdzenie Hellmanna–Feynmana dla interpolacji metryki w `curvedJrDiracH` BEZ hipotezy `hHΨ` (§5.5b raportu 94):**
hipoteza pochodnej rodziny jest tu wyprowadzana automatycznie z `curvedJrDiracH_affine` oraz `curvedJrDiracH_hasDerivAt`. -/
theorem hellmann_feynman_curvedJr_interp_auto (m r gY : ℝ)
    (α₀ α₁ : ScalarField n) (w₀ w₁ : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (Ψ : ℝ → DoubletField n) (dΨ : DoubletField n)
    (hΨ : HasDoubletDerivAt Ψ dΨ 0)
    (E : ℝ → ℝ) (E' : ℝ) (hE : HasDerivAt E E' 0)
    (hEig : ∀ s x i,
      curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
        (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i = (E s : ℂ) • Ψ s x i) :
    let H0 := curvedJrDiracH m r gY α₀ w₀ U Φ
    let H1 := curvedJrDiracH m r gY α₁ w₁ U Φ
    E' * (∑ x : Sites n, jrDensity (Ψ 0 x)) =
      (∑ x : Sites n, jrInner (Ψ 0 x) (fun i => H1 (Ψ 0) x i - H0 (Ψ 0) x i)).re := by
  have hd0 := curvedJrDiracH_hasDerivAt m r gY α₀ w₀ U Φ Ψ dΨ 0 hΨ
  have hd1 := curvedJrDiracH_hasDerivAt m r gY α₁ w₁ U Φ Ψ dΨ 0 hΨ
  have h1ms : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1 : ℂ) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0))
    refine h.congr_deriv ?_; simp
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
    refine h.congr_deriv ?_; simp
  have hComb {f0 f1 : ℝ → ℂ} {df0 df1 : ℂ}
      (hf0 : HasDerivAt f0 df0 0) (hf1 : HasDerivAt f1 df1 0) :
      HasDerivAt (fun s => ((1 - s : ℝ) : ℂ) * f0 s + (s : ℂ) * f1 s)
        (df0 + (f1 0 - f0 0)) 0 := by
    have h := (h1ms.mul hf0).add (hs.mul hf1)
    refine h.congr_deriv ?_
    simp
    ring
  have hHΨ : ∀ x i,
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
        ((H0 dΨ x i).2.2 + ((H1 (Ψ 0) x i).2.2 - (H0 (Ψ 0) x i).2.2)) 0 := by
    intro x i
    have hAff (s : ℝ) := curvedJrDiracH_affine m r gY s α₀ α₁ w₀ w₁ U Φ (Ψ s) x i
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : (fun s => (curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
          (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i).1.1) =
          fun s => ((1 - s : ℝ) : ℂ) * (curvedJrDiracH m r gY α₀ w₀ U Φ (Ψ s) x i).1.1 +
            (s : ℂ) * (curvedJrDiracH m r gY α₁ w₁ U Φ (Ψ s) x i).1.1 := by
        funext s; simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg (fun p => p.1.1) (hAff s)
      rw [heq]; exact hComb (hd0 x i).1 (hd1 x i).1
    · have heq : (fun s => (curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
          (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i).1.2) =
          fun s => ((1 - s : ℝ) : ℂ) * (curvedJrDiracH m r gY α₀ w₀ U Φ (Ψ s) x i).1.2 +
            (s : ℂ) * (curvedJrDiracH m r gY α₁ w₁ U Φ (Ψ s) x i).1.2 := by
        funext s; simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using congrArg (fun p => p.1.2) (hAff s)
      rw [heq]; exact hComb (hd0 x i).2.1 (hd1 x i).2.1
    · have heq : (fun s => (curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
          (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i).2.1) =
          fun s => ((1 - s : ℝ) : ℂ) * (curvedJrDiracH m r gY α₀ w₀ U Φ (Ψ s) x i).2.1 +
            (s : ℂ) * (curvedJrDiracH m r gY α₁ w₁ U Φ (Ψ s) x i).2.1 := by
        funext s; simpa only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul] using congrArg (fun p => p.2.1) (hAff s)
      rw [heq]; exact hComb (hd0 x i).2.2.1 (hd1 x i).2.2.1
    · have heq : (fun s => (curvedJrDiracH m r gY (fun y => (1 - s) * α₀ y + s * α₁ y)
          (fun a y => (1 - s) * w₀ a y + s * w₁ a y) U Φ (Ψ s) x i).2.2) =
          fun s => ((1 - s : ℝ) : ℂ) * (curvedJrDiracH m r gY α₀ w₀ U Φ (Ψ s) x i).2.2 +
            (s : ℂ) * (curvedJrDiracH m r gY α₁ w₁ U Φ (Ψ s) x i).2.2 := by
        funext s; simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg (fun p => p.2.2) (hAff s)
      rw [heq]; exact hComb (hd0 x i).2.2.2 (hd1 x i).2.2.2
  exact hellmann_feynman_curvedJr_interp m r gY α₀ α₁ w₀ w₁ U Φ hΦ Ψ dΨ hΨ E E' hE hEig hHΨ

/-! ### 3. Hellmann–Feynman po masie `m_bare` i chiralne przesunięcie ku czerwieni (§5.5c) -/

/-- Liniowa zależność `curvedJrDiracH` od gołej masy `m`:
`H(m) Ψ = H(m₀) Ψ + ((m - m₀) * α(x)) • betaAct (Ψ x)`. -/
theorem curvedJrDiracH_mass_shift (m m₀ r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    curvedJrDiracH m r gY α w U Φ Ψ x i =
      curvedJrDiracH m₀ r gY α w U Φ Ψ x i +
        (((m - m₀) * α x : ℝ) : ℂ) • betaAct (Ψ x) i := by
  have hMass :
      curvedJrOnsiteMass m r α w x = curvedJrOnsiteMass m₀ r α w x + (m - m₀) * α x := by
    unfold curvedJrOnsiteMass; ring
  unfold curvedJrDiracH betaAct
  rw [hMass]
  apply Prod.ext <;> apply Prod.ext <;> simp <;> ring

/-- **Twierdzenie Hellmanna–Feynmana po gołej masie `m_bare` dla `curvedJrDiracH` (§5.5c raportu 94):**
bez założenia `hHΨ`: `E'(m₀) * ‖Ψ(m₀)‖² = Re ⟨Ψ(m₀), α β Ψ(m₀)⟩`. -/
theorem hellmann_feynman_curvedJr_mass (m₀ r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (Ψ : ℝ → DoubletField n) (dΨ : DoubletField n)
    (hΨ : HasDoubletDerivAt Ψ dΨ m₀)
    (E : ℝ → ℝ) (E' : ℝ) (hE : HasDerivAt E E' m₀)
    (hEig : ∀ m x i, curvedJrDiracH m r gY α w U Φ (Ψ m) x i = (E m : ℂ) • Ψ m x i) :
    E' * (∑ x : Sites n, jrDensity (Ψ m₀ x)) =
      (∑ x : Sites n, (α x : ℂ) * jrInner (Ψ m₀ x) (betaAct (Ψ m₀ x))).re := by
  have hd0 := curvedJrDiracH_hasDerivAt m₀ r gY α w U Φ Ψ dΨ m₀ hΨ
  have hlin (c : ℝ) : HasDerivAt (fun m : ℝ => (((m - m₀) * c : ℝ) : ℂ)) (c : ℂ) m₀ := by
    have h1 : HasDerivAt (fun m : ℝ => (m - m₀) * c) c m₀ := by
      have hd := ((hasDerivAt_id m₀).sub (hasDerivAt_const m₀ m₀)).mul_const c
      refine hd.congr_deriv ?_; ring
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt m₀ h1
  have hAdd {f g : ℝ → ℂ} {df dg : ℂ} (c : ℝ)
      (hf : HasDerivAt f df m₀) (hg : HasDerivAt g dg m₀) :
      HasDerivAt (fun m => f m + (((m - m₀) * c : ℝ) : ℂ) * g m) (df + (c : ℂ) * g m₀) m₀ := by
    have h := hf.add ((hlin c).mul hg)
    refine h.congr_deriv ?_
    simp
  let dHΨ₀ : DoubletField n := fun x i => (α x : ℂ) • betaAct (Ψ m₀ x) i
  have hHΨ : ∀ x i,
      HasDerivAt (fun m => (curvedJrDiracH m r gY α w U Φ (Ψ m) x i).1.1)
        ((curvedJrDiracH m₀ r gY α w U Φ dΨ x i).1.1 + (dHΨ₀ x i).1.1) m₀ ∧
      HasDerivAt (fun m => (curvedJrDiracH m r gY α w U Φ (Ψ m) x i).1.2)
        ((curvedJrDiracH m₀ r gY α w U Φ dΨ x i).1.2 + (dHΨ₀ x i).1.2) m₀ ∧
      HasDerivAt (fun m => (curvedJrDiracH m r gY α w U Φ (Ψ m) x i).2.1)
        ((curvedJrDiracH m₀ r gY α w U Φ dΨ x i).2.1 + (dHΨ₀ x i).2.1) m₀ ∧
      HasDerivAt (fun m => (curvedJrDiracH m r gY α w U Φ (Ψ m) x i).2.2)
        ((curvedJrDiracH m₀ r gY α w U Φ dΨ x i).2.2 + (dHΨ₀ x i).2.2) m₀ := by
    intro x i
    have hsh (m : ℝ) := curvedJrDiracH_mass_shift m m₀ r gY α w U Φ (Ψ m) x i
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : (fun m => (curvedJrDiracH m r gY α w U Φ (Ψ m) x i).1.1) =
          fun m => (curvedJrDiracH m₀ r gY α w U Φ (Ψ m) x i).1.1 +
            (((m - m₀) * α x : ℝ) : ℂ) * (Ψ m x i).2.1 := by
        funext m; simpa only [betaAct, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg (fun p => p.1.1) (hsh m)
      rw [heq]; exact hAdd (α x) (hd0 x i).1 (hΨ x i).2.2.1
    · have heq : (fun m => (curvedJrDiracH m r gY α w U Φ (Ψ m) x i).1.2) =
          fun m => (curvedJrDiracH m₀ r gY α w U Φ (Ψ m) x i).1.2 +
            (((m - m₀) * α x : ℝ) : ℂ) * (Ψ m x i).2.2 := by
        funext m; simpa only [betaAct, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using congrArg (fun p => p.1.2) (hsh m)
      rw [heq]; exact hAdd (α x) (hd0 x i).2.1 (hΨ x i).2.2.2
    · have heq : (fun m => (curvedJrDiracH m r gY α w U Φ (Ψ m) x i).2.1) =
          fun m => (curvedJrDiracH m₀ r gY α w U Φ (Ψ m) x i).2.1 +
            (((m - m₀) * α x : ℝ) : ℂ) * (Ψ m x i).1.1 := by
        funext m; simpa only [betaAct, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul] using congrArg (fun p => p.2.1) (hsh m)
      rw [heq]; exact hAdd (α x) (hd0 x i).2.2.1 (hΨ x i).1
    · have heq : (fun m => (curvedJrDiracH m r gY α w U Φ (Ψ m) x i).2.2) =
          fun m => (curvedJrDiracH m₀ r gY α w U Φ (Ψ m) x i).2.2 +
            (((m - m₀) * α x : ℝ) : ℂ) * (Ψ m x i).1.2 := by
        funext m; simpa only [betaAct, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg (fun p => p.2.2) (hsh m)
      rw [heq]; exact hAdd (α x) (hd0 x i).2.2.2 (hΨ x i).2.1
  have hHF := hellmann_feynman_doublet (fun m => curvedJrDiracH m r gY α w U Φ) m₀
    (curvedJrDiracH_hermitian m₀ r gY α w U Φ hΦ) Ψ dΨ hΨ E E' hE hEig dHΨ₀ hHΨ
  rw [hHF]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold jrInner diracInner dHΨ₀
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]

/-- **Chiralne przesunięcie ku czerwieni `E'(m₀) = -⟨α⟩_mode` (§5.5c raportu 94, Raport 89 Część III):**
dla modu chiralnego `betaAct (Ψ m₀) = -Ψ m₀` pochodna energii po gołej masie `m_bare` wynosi dokładnie
`E'(m₀) * ‖Ψ(m₀)‖² = -∑ x, α(x) * jrDensity (Ψ m₀ x)` (wyjaśnia `E₀ ≈ -m_bare ⟨α⟩_mode` do `10⁻⁴` w 6B). -/
theorem hellmann_feynman_curvedJr_mass_chiral (m₀ r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (Ψ : ℝ → DoubletField n) (dΨ : DoubletField n)
    (hΨ : HasDoubletDerivAt Ψ dΨ m₀)
    (E : ℝ → ℝ) (E' : ℝ) (hE : HasDerivAt E E' m₀)
    (hEig : ∀ m x i, curvedJrDiracH m r gY α w U Φ (Ψ m) x i = (E m : ℂ) • Ψ m x i)
    (hChiral : ∀ x i, betaAct (Ψ m₀ x) i = -(Ψ m₀ x i)) :
    E' * (∑ x : Sites n, jrDensity (Ψ m₀ x)) =
      -(∑ x : Sites n, α x * jrDensity (Ψ m₀ x)) := by
  have hHF := hellmann_feynman_curvedJr_mass m₀ r gY α w U Φ hΦ Ψ dΨ hΨ E E' hE hEig
  rw [hHF]
  have hterm (x : Sites n) :
      ((α x : ℂ) * jrInner (Ψ m₀ x) (betaAct (Ψ m₀ x))).re = -(α x * jrDensity (Ψ m₀ x)) := by
    have hC : jrInner (Ψ m₀ x) (betaAct (Ψ m₀ x)) = -((jrDensity (Ψ m₀ x) : ℝ) : ℂ) := by
      unfold jrInner jrDensity
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hChiral x i]
      unfold diracInner diracDensity
      have h1 : pairInner (Ψ m₀ x i).1 (-(Ψ m₀ x i).1) = -(normSq (Ψ m₀ x i).1 : ℂ) := by
        have : -(Ψ m₀ x i).1 = (-1 : ℂ) • (Ψ m₀ x i).1 := by simp
        rw [this, pairInner_smul_right, pairInner_self]; ring
      have h2 : pairInner (Ψ m₀ x i).2 (-(Ψ m₀ x i).2) = -(normSq (Ψ m₀ x i).2 : ℂ) := by
        have : -(Ψ m₀ x i).2 = (-1 : ℂ) • (Ψ m₀ x i).2 := by simp
        rw [this, pairInner_smul_right, pairInner_self]; ring
      push_cast
      rw [Prod.fst_neg, Prod.snd_neg, h1, h2]
      ring
    rw [hC]
    simp [Complex.mul_re]
  rw [Complex.re_sum]
  simp_rw [hterm, Finset.sum_neg_distrib]

/-! ### 4. Twierdzenie chiralne o zerowaniu efektu Zeemana (`chiral_zeeman_no_go`, Raport 89 §4.1) -/

omit [∀ a, NeZero (n a)] in
/-- **Twierdzenie chiralne o zerowaniu efektu Zeemana 1. rzędu (Raport 89 §4.1):**
dla dowolnego zaburzenia `V` antykomutującego z `betaAct` (jak `-q_ext α · A_ext`) i dowolnych
dwóch stanów `Ψ₁, Ψ₂` tej samej chiralności `s` (`s² = 1`, tzn. `s = ±1`) element macierzowy
`∑ x, jrInner (Ψ₁ x) (V Ψ₂ x)` znika tożsamościowo (wyjaśnia zanik `μ_eff → 0` dla `T = 1` w `L → ∞`). -/
theorem chiral_zeeman_no_go
    (V : DoubletField n → DoubletField n)
    (hSmul : ∀ (c : ℂ) (Ψ : DoubletField n) x i, V (fun y j => c • Ψ y j) x i = c • V Ψ x i)
    (hAnti : ∀ Ψ x i, V (fun y => betaAct (Ψ y)) x i = -(betaAct (V Ψ x) i))
    {s : ℝ} (hs : s ^ 2 = 1)
    (Ψ₁ Ψ₂ : DoubletField n)
    (hC1 : ∀ x i, betaAct (Ψ₁ x) i = (s : ℂ) • Ψ₁ x i)
    (hC2 : ∀ x i, betaAct (Ψ₂ x) i = (s : ℂ) • Ψ₂ x i) :
    (∑ x : Sites n, jrInner (Ψ₁ x) (V Ψ₂ x)) = 0 := by
  have h1 : (fun y => betaAct (Ψ₂ y)) = fun y i => (s : ℂ) • Ψ₂ y i := by
    funext y i; exact hC2 y i
  have hLHS :
      (∑ x : Sites n, jrInner (Ψ₁ x) (V (fun y => betaAct (Ψ₂ y)) x)) =
      (s : ℂ) * (∑ x : Sites n, jrInner (Ψ₁ x) (V Ψ₂ x)) := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jrInner diracInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSmul (s : ℂ) Ψ₂ x i]
    simp only [Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
  have hRHS :
      (∑ x : Sites n, jrInner (Ψ₁ x) (V (fun y => betaAct (Ψ₂ y)) x)) =
      -((s : ℂ) * (∑ x : Sites n, jrInner (Ψ₁ x) (V Ψ₂ x))) := by
    have hstep1 :
        (∑ x : Sites n, jrInner (Ψ₁ x) (V (fun y => betaAct (Ψ₂ y)) x)) =
        ∑ x : Sites n, -jrInner (betaAct (Ψ₁ x)) (V Ψ₂ x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hVneg : V (fun y => betaAct (Ψ₂ y)) x = fun i => -(betaAct (V Ψ₂ x) i) := by
        funext i; exact hAnti Ψ₂ x i
      rw [hVneg, ← betaAct_hermitian]
      unfold jrInner diracInner
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1' : pairInner (Ψ₁ x i).1 (-(betaAct (V Ψ₂ x) i).1) =
          -pairInner (Ψ₁ x i).1 (betaAct (V Ψ₂ x) i).1 := by
        have : -(betaAct (V Ψ₂ x) i).1 = (-1 : ℂ) • (betaAct (V Ψ₂ x) i).1 := by simp
        rw [this, pairInner_smul_right]; ring
      have h2' : pairInner (Ψ₁ x i).2 (-(betaAct (V Ψ₂ x) i).2) =
          -pairInner (Ψ₁ x i).2 (betaAct (V Ψ₂ x) i).2 := by
        have : -(betaAct (V Ψ₂ x) i).2 = (-1 : ℂ) • (betaAct (V Ψ₂ x) i).2 := by simp
        rw [this, pairInner_smul_right]; ring
      rw [Prod.fst_neg, Prod.snd_neg, h1', h2']
      ring
    rw [hstep1, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jrInner diracInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC1 x i]
    have hst : star (s : ℂ) = (s : ℂ) := by simp
    simp only [Prod.smul_fst, Prod.smul_snd, pairInner_smul_left, hst, mul_add]
  have h2s : (2 : ℂ) * (s : ℂ) * (∑ x : Sites n, jrInner (Ψ₁ x) (V Ψ₂ x)) = 0 := by
    linear_combination hRHS - hLHS
  have hs_ne : (s : ℂ) ≠ 0 := by
    intro h0
    have h0r : s = 0 := Complex.ofReal_eq_zero.mp h0
    rw [h0r] at hs
    norm_num at hs
  have h2s_ne : (2 : ℂ) * (s : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs_ne
  exact (mul_eq_zero.mp h2s).resolve_left h2s_ne

omit [∀ a, NeZero (n a)] in
/-- **Każde zaburzenie kinetyczne postaci `(K ψ_L, -K ψ_R)` (np. `-q_ext α · A_ext` z Raportu 89 §4.1)
antykomutuje z `betaAct`**, stąd na mocy `chiral_zeeman_no_go` ma ściśle zerowy element macierzowy
między dowolnymi dwoma modami zerowymi tej samej chiralności. -/
theorem kinetic_perturbation_anticomm_betaAct
    (K : (Sites n → Fin 2 → SeedPair) → Sites n → Fin 2 → SeedPair) :
    let V : DoubletField n → DoubletField n := fun Ψ x i =>
      (K (fun y j => (Ψ y j).1) x i, -(K (fun y j => (Ψ y j).2) x i))
    ∀ Ψ x i, V (fun y => betaAct (Ψ y)) x i = -(betaAct (V Ψ x) i) := by
  intro V Ψ x i
  unfold V betaAct
  apply Prod.ext <;> simp

end AutoHFAndChiralNoGo

#print axioms lllDiracSpinor_ne_zero
#print axioms lllDiracSpinor_derivs
#print axioms lllDiracSpinor_spin_eigen
#print axioms lllDiracSpinor_diracWilson_eigen
#print axioms curvedJrDiracH_hasDerivAt
#print axioms hellmann_feynman_curvedJr_interp_auto
#print axioms betaAct_involutive
#print axioms betaAct_hermitian
#print axioms curvedJrDiracH_mass_shift
#print axioms hellmann_feynman_curvedJr_mass
#print axioms hellmann_feynman_curvedJr_mass_chiral
#print axioms chiral_zeeman_no_go
#print axioms kinetic_perturbation_anticomm_betaAct

end SeedCore.L5_SpinorLLLAndChiralHF
