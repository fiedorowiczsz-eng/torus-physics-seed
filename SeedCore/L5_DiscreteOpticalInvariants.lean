import SeedCore.L5_OpticalMaxwellLattice
import SeedCore.L5_BargmannCounterexampleAndOpticsLink

/-!
# SeedCore.L5_DiscreteOpticalInvariants — Dokładny niezmiennik energii `shadowEnergy`, dyspersja kroku `opticalYeeStep`, poprawka Shapiro `sec³(k₀/2)` oraz pełny przypadek Nordströma

Fala 19 — zamyka wprost wszystkie cztery otwarte propozycje z §5.6 raportu 64 (`64_RAPORT_FALA18_BARGMANN_OPTICS_PLEBANSKI.txt`)
oraz formalizuje korektę kratową `sec³(k₀/2)` dla opóźnienia Shapiro z protokołu 66 (`66_PROTOKOL_4B_OPTICAL_EM.md` §4):

1. **Dokładny przypadek Nordströma we wszystkich rzędach i jawne oszacowanie reszty `O(Φ²)` (§5.6a, §5.6b):**
   - `opticalIndex_nordstrom_eq_one` i `opticalSpeed_nordstrom_eq_one`: dla `γ = -1` oraz `0 < 1 + 2 Φ`
     zachodzi dokładnie `opticalIndex (-1) Φ = 1` i `opticalSpeed (-1) Φ = 1` (we wszystkich rzędach `Φ`).
   - `opticalIndex_sq_sub_linear_sq` oraz `opticalIndex_sub_linear_abs_le`: dla `-1 ≤ γ` i `-(1/4) ≤ Φ ≤ 0`
     jawna granica kwadratowa `|opticalIndex γ Φ - (1 - (1 + γ) Φ)| ≤ (1 + γ) (|3 - γ| + (1 + γ)/2) Φ²`.
2. **Dokładny niezmiennik energii kroku dyskretnego `opticalYeeStep` (§5.6d, Bramka L5 i P2 w 4B):**
   - `shadowEnergy dt ne np A E := opticalEnergy ne np A E - (dt² / 8) * (1/2) * ∑ (flux E)² / np`.
   - `shadowEnergy_eq_opticalEnergy_sub_curl`: równoważność z postacią `opticalEnergy - (dt² / 8) ⟨E, opticalCurlB E⟩`.
   - `opticalYeeStep_shadowEnergy_exact`: dla DOWOLNEGO kroku `dt : ℝ`, dowolnych `ne ≠ 0`, symetrycznych `np`
     i dowolnego stanu `(A, E)` zachodzi ŚCIŚLE `shadowEnergy dt ne np (step.1) (step.2) = shadowEnergy dt ne np A E`.
3. **Dokładna dyspersja kroku leapfrog `opticalYeeStep` na modach własnych i fali płaskiej (§5.6c, Bramka L6 w 4B):**
   - `opticalYeeStep_eigenmode_one_step` i `opticalYeeStep_eigenmode_iter`: dla dowolnego modu własnego `P`
     operatora `ne⁻¹ · opticalCurlB np` z wartością własną `ω²` oraz częstości dyskretnej `ω̃` spełniającej
     `sin(ω̃ dt / 2) = ω dt / 2` (`cos(ω̃ dt / 2) ≠ 0`), `k`-krotna iteracja `opticalYeeStep` ze stanu `(P, 0)` daje
     DOKŁADNIE `(cos(k ω̃ dt) • P, (ω / cos(ω̃ dt / 2)) sin(k ω̃ dt) • P)`.
   - `planeCosMode_eigenmode`: w jednorodnym ośrodku `n₀ > 0` fala płaska `planeCosMode mode` jest dokładnym
     modem własnym z wartością własną `(waveOmega0 n mode / n₀)²`.
4. **Kratowa poprawka opóźnienia grupowego Shapiro `sec³(k₀/2)` vs `sec(k₀/2)` (Protokół 66 §4, Bramka L7a/L7b):**
   - `latticeGroupSlownessHom_hasDerivAt_one`: przy stałym `k₀` (ośrodek jednorodny L7a) pochodna powolności grupowej
     w `n = 1` wynosi `(cos(k₀/2))⁻¹ = sec(k₀/2)`.
   - `latticeGroupSlownessShapiro_hasDerivAt_one`: przy stałej częstości `ω = 2 sin(k₀/2)` (pakiet wchodzący z próżni,
     Shapiro L7b) pochodna powolności grupowej w `n = 1` wynosi `((cos(k₀/2))³)⁻¹ = sec³(k₀/2)`.
   - `shapiro_lattice_factor_gt_hom`: dla `0 < cos(k₀/2)` i `sin(k₀/2) ≠ 0` zachodzi ściśle `sec(k₀/2) < sec³(k₀/2)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_DiscreteOpticalInvariants

open Real
open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalMaxwellLattice
open scoped BigOperators

/-! ### 1. Dokładny przypadek Nordströma (`γ = -1`) we wszystkich rzędach i granica reszty `O(Φ²)` -/

/-- **Teoria skalarna Nordströma (`γ = -1`) ma dokładnie `opticalIndex (-1) Φ = 1` we wszystkich rzędach `Φ`:**
dla każdego potencjału spełniającego `0 < 1 + 2 Φ` metryka konforemnie płaska w ogóle nie zmienia
współczynnika załamania światła (niezależnie od rzędu rozwinięcia w słabym polu). -/
theorem opticalIndex_nordstrom_eq_one {Φ : ℝ} (hΦ : 0 < 1 + 2 * Φ) :
    opticalIndex (-1) Φ = 1 := by
  unfold opticalIndex
  have hnum : 1 - 2 * (-1 : ℝ) * Φ = 1 + 2 * Φ := by ring
  rw [hnum, div_self hΦ.ne', Real.sqrt_one]

/-- W teorii Nordströma (`γ = -1`) prędkość współrzędnościowa światła wynosi dokładnie `1` dla każdego `1 + 2 Φ > 0`. -/
theorem opticalSpeed_nordstrom_eq_one {Φ : ℝ} (hΦ : 0 < 1 + 2 * Φ) :
    opticalSpeed (-1) Φ = 1 := by
  unfold opticalSpeed
  rw [opticalIndex_nordstrom_eq_one hΦ, inv_one]

/-- Dokładna tożsamość różnicy kwadratów między pełnym `opticalIndex γ Φ` a jego liniowym rozwinięciem. -/
theorem opticalIndex_sq_sub_linear_sq {γ Φ : ℝ} (hden : 0 < 1 + 2 * Φ) (hnum : 0 ≤ 1 - 2 * γ * Φ) :
    (opticalIndex γ Φ) ^ 2 - (1 - (1 + γ) * Φ) ^ 2 =
      Φ ^ 2 * (1 + γ) * (3 - γ - 2 * (1 + γ) * Φ) / (1 + 2 * Φ) := by
  unfold opticalIndex
  rw [Real.sq_sqrt (div_nonneg hnum hden.le)]
  field_simp [hden.ne']
  ring

/-- **Jawne, ilościowe oszacowanie reszty kwadratowej `O(Φ²)` dla `opticalIndex γ Φ`:**
dla dowolnego `γ ≥ -1` oraz studni potencjału `-(1/4) ≤ Φ ≤ 0` zachodzi:
`|opticalIndex γ Φ - (1 - (1 + γ) * Φ)| ≤ (1 + γ) * (|3 - γ| + (1 + γ) / 2) * Φ²`. -/
theorem opticalIndex_sub_linear_abs_le {γ Φ : ℝ}
    (hγ : -1 ≤ γ) (hΦlo : -(1 / 4 : ℝ) ≤ Φ) (hΦle : Φ ≤ 0) :
    |opticalIndex γ Φ - (1 - (1 + γ) * Φ)| ≤
      (1 + γ) * (|3 - γ| + (1 + γ) / 2) * Φ ^ 2 := by
  have h1g : 0 ≤ 1 + γ := by linarith
  have hden_ge : (1 / 2 : ℝ) ≤ 1 + 2 * Φ := by linarith
  have hden : 0 < 1 + 2 * Φ := by linarith
  have hnum_ge : 1 + 2 * Φ ≤ 1 - 2 * γ * Φ := by nlinarith
  have hnum : 0 ≤ 1 - 2 * γ * Φ := by linarith
  have hfrac_ge : 1 ≤ (1 - 2 * γ * Φ) / (1 + 2 * Φ) := (one_le_div hden).mpr hnum_ge
  have hidx_ge : 1 ≤ opticalIndex γ Φ := by
    unfold opticalIndex
    have h := Real.sqrt_le_sqrt hfrac_ge
    rwa [Real.sqrt_one] at h
  have hlin_ge : 1 ≤ 1 - (1 + γ) * Φ := by nlinarith
  have hsum_ge : 2 ≤ opticalIndex γ Φ + (1 - (1 + γ) * Φ) := by linarith
  have hsum_pos : 0 < opticalIndex γ Φ + (1 - (1 + γ) * Φ) := by linarith
  have hprod_ge : 1 ≤ (opticalIndex γ Φ + (1 - (1 + γ) * Φ)) * (1 + 2 * Φ) := by nlinarith
  have hdiff_eq :
      opticalIndex γ Φ - (1 - (1 + γ) * Φ) =
        (Φ ^ 2 * (1 + γ) * (3 - γ - 2 * (1 + γ) * Φ)) /
          ((opticalIndex γ Φ + (1 - (1 + γ) * Φ)) * (1 + 2 * Φ)) := by
    have hsq := opticalIndex_sq_sub_linear_sq hden hnum
    have hfac :
        (opticalIndex γ Φ - (1 - (1 + γ) * Φ)) * (opticalIndex γ Φ + (1 - (1 + γ) * Φ)) =
          (opticalIndex γ Φ) ^ 2 - (1 - (1 + γ) * Φ) ^ 2 := by ring
    rw [eq_div_iff (mul_ne_zero hsum_pos.ne' hden.ne')]
    have hmul := congrArg (fun z => z * (1 + 2 * Φ)) (hfac.trans hsq)
    simp only [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  have hinner : |3 - γ - 2 * (1 + γ) * Φ| ≤ |3 - γ| + (1 + γ) / 2 := by
    have htri : |3 - γ - 2 * (1 + γ) * Φ| ≤ |3 - γ| + |-(2 * (1 + γ) * Φ)| := by
      simpa [sub_eq_add_neg] using abs_add_le (3 - γ) (-(2 * (1 + γ) * Φ))
    have hterm : |-(2 * (1 + γ) * Φ)| = 2 * (1 + γ) * (-Φ) := by
      rw [abs_neg, abs_of_nonpos (by nlinarith)]
      ring
    have hbd : 2 * (1 + γ) * (-Φ) ≤ (1 + γ) / 2 := by nlinarith
    linarith
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hsum_pos hden)]
  have hdiv_le :
      |Φ ^ 2 * (1 + γ) * (3 - γ - 2 * (1 + γ) * Φ)| /
        ((opticalIndex γ Φ + (1 - (1 + γ) * Φ)) * (1 + 2 * Φ)) ≤
      |Φ ^ 2 * (1 + γ) * (3 - γ - 2 * (1 + γ) * Φ)| :=
    div_le_self (abs_nonneg _) hprod_ge
  have habs_num :
      |Φ ^ 2 * (1 + γ) * (3 - γ - 2 * (1 + γ) * Φ)| =
        Φ ^ 2 * (1 + γ) * |3 - γ - 2 * (1 + γ) * Φ| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Φ), abs_of_nonneg h1g]
  have hmul_le :
      Φ ^ 2 * (1 + γ) * |3 - γ - 2 * (1 + γ) * Φ| ≤
        Φ ^ 2 * (1 + γ) * (|3 - γ| + (1 + γ) / 2) :=
    mul_le_mul_of_nonneg_left hinner (mul_nonneg (sq_nonneg Φ) h1g)
  linarith

/-! ### 2. Dokładny niezmiennik energii (`shadowEnergy`) kroku dyskretnego `opticalYeeStep` -/

section DiscreteOpticalLattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Zmodyfikowana energia („shadow energy”) schematu `opticalYeeStep`:
`H̃(A, E) = opticalEnergy ne np A E - (dt² / 8) · (1/2) ∑_{a,b,x} (flux E a b x)² / np a b x`. -/
def shadowEnergy (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n) : ℝ :=
  opticalEnergy ne np A E -
    (dt ^ 2 / 8 : ℝ) *
      ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x)

/-- Związek `shadowEnergy` z iloczynem skalarnym `⟨E, opticalCurlB np E⟩` przez `optical_ibp`. -/
theorem shadowEnergy_eq_opticalEnergy_sub_curl (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (hSymm : ∀ a b x, np a b x = np b a x) (A E : LinkArray n) :
    shadowEnergy dt ne np A E =
      opticalEnergy ne np A E -
        (dt ^ 2 / 8 : ℝ) * (∑ a : Fin 3, ∑ x : Sites n, E a x * opticalCurlB np E a x) := by
  unfold shadowEnergy
  have hibp := optical_ibp np hSymm E E
  have hsq :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, flux E a b x * flux E a b x / np a b x) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun x _ => by rw [sq]
  rw [← hsq, hibp]

/-- **Ścisłe zachowanie zmodyfikowanej energii `shadowEnergy` przez krok dyskretny `opticalYeeStep`:**
zachodzi dla DOWOLNEGO kroku `dt : ℝ`, dowolnych nieznikających `ne`, symetrycznych `np`
i dowolnego stanu `(A, E)` na 3-torusie `Sites n` (bez warunku CFL i bez przybliżeń!). -/
theorem opticalYeeStep_shadowEnergy_exact (dt : ℝ) {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hSymm : ∀ a b x, np a b x = np b a x)
    (s : LinkArray n × LinkArray n) :
    shadowEnergy dt ne np (opticalYeeStep dt ne np s).1 (opticalYeeStep dt ne np s).2 =
      shadowEnergy dt ne np s.1 s.2 := by
  let A_half : LinkArray n := fun a x => s.1 a x - (dt / 2) * s.2 a x
  let E_new : LinkArray n := fun a x => s.2 a x + dt * ((ne a x)⁻¹ * opticalCurlB np A_half a x)
  let A_new : LinkArray n := fun a x => A_half a x - (dt / 2) * E_new a x
  have hflux_old (a b : Fin 3) (x : Sites n) :
      flux s.1 a b x = flux A_half a b x + (dt / 2) * flux s.2 a b x := by
    unfold flux A_half; ring
  have hflux_new (a b : Fin 3) (x : Sites n) :
      flux A_new a b x = flux A_half a b x - (dt / 2) * flux E_new a b x := by
    unfold flux A_new; ring
  have hB_old :
      (1 / 4 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux s.1 a b x) ^ 2 / np a b x) -
      (dt ^ 2 / 8 : ℝ) * ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux s.2 a b x) ^ 2 / np a b x) =
      (1 / 4 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux A_half a b x) ^ 2 / np a b x) +
      (dt / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
        flux A_half a b x * flux s.2 a b x / np a b x) := by
    have hpt (a b : Fin 3) (x : Sites n) :
        (1 / 4 : ℝ) * ((flux s.1 a b x) ^ 2 / np a b x) -
        (dt ^ 2 / 16 : ℝ) * ((flux s.2 a b x) ^ 2 / np a b x) =
        (1 / 4 : ℝ) * ((flux A_half a b x) ^ 2 / np a b x) +
        (dt / 4 : ℝ) * (flux A_half a b x * flux s.2 a b x / np a b x) := by
      rw [hflux_old a b x]; ring
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ =>
        Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt a b x
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hB_new :
      (1 / 4 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux A_new a b x) ^ 2 / np a b x) -
      (dt ^ 2 / 8 : ℝ) * ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E_new a b x) ^ 2 / np a b x) =
      (1 / 4 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux A_half a b x) ^ 2 / np a b x) -
      (dt / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
        flux A_half a b x * flux E_new a b x / np a b x) := by
    have hpt (a b : Fin 3) (x : Sites n) :
        (1 / 4 : ℝ) * ((flux A_new a b x) ^ 2 / np a b x) -
        (dt ^ 2 / 16 : ℝ) * ((flux E_new a b x) ^ 2 / np a b x) =
        (1 / 4 : ℝ) * ((flux A_half a b x) ^ 2 / np a b x) -
        (dt / 4 : ℝ) * (flux A_half a b x * flux E_new a b x / np a b x) := by
      rw [hflux_new a b x]; ring
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ =>
        Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt a b x
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hE_diff :
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (E_new a x) ^ 2) -
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (s.2 a x) ^ 2) =
      (dt / 2 : ℝ) * (∑ a : Fin 3, ∑ x : Sites n, E_new a x * opticalCurlB np A_half a x) +
      (dt / 2 : ℝ) * (∑ a : Fin 3, ∑ x : Sites n, s.2 a x * opticalCurlB np A_half a x) := by
    have hpt (a : Fin 3) (x : Sites n) :
        (1 / 2 : ℝ) * (ne a x * (E_new a x) ^ 2) - (1 / 2 : ℝ) * (ne a x * (s.2 a x) ^ 2) =
        (dt / 2 : ℝ) * (E_new a x * opticalCurlB np A_half a x) +
        (dt / 2 : ℝ) * (s.2 a x * opticalCurlB np A_half a x) := by
      have hne' := hne a x
      have hkick : ne a x * (E_new a x - s.2 a x) = dt * opticalCurlB np A_half a x := by
        dsimp only [E_new]
        field_simp [hne']
        ring
      have hsq : ne a x * (E_new a x) ^ 2 - ne a x * (s.2 a x) ^ 2 =
          (E_new a x + s.2 a x) * (ne a x * (E_new a x - s.2 a x)) := by ring
      rw [hkick] at hsq
      linear_combination (1 / 2 : ℝ) * hsq
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hpt a x
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hibp_old := optical_ibp np hSymm A_half s.2
  have hibp_new := optical_ibp np hSymm A_half E_new
  change shadowEnergy dt ne np A_new E_new = shadowEnergy dt ne np s.1 s.2
  unfold shadowEnergy opticalEnergy
  linear_combination hE_diff + hB_new - hB_old - (dt / 2) * hibp_new - (dt / 2) * hibp_old

/-! ### 3. Dokładna dyspersja kroku leapfrog `opticalYeeStep` na modach własnych i fali płaskiej -/

private lemma opticalCurlB_smul (np : PlaqWeight n) (c : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    opticalCurlB np (fun b y => c * A b y) a x = c * opticalCurlB np A a x := by
  have hfl (b : Fin 3) (y : Sites n) :
      flux (fun d z => c * A d z) a b y = c * flux A a b y := by
    unfold flux; ring
  unfold opticalCurlB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hfl b x, hfl b (before b x)]
  ring

/-- **Pojedynczy krok `opticalYeeStep` na dowolnym modzie własnym `P` operatora `ne⁻¹ · opticalCurlB np`:**
jeśli `ne⁻¹ · opticalCurlB np P = ω² P` i `sin(θ/2) = ω dt / 2` (`cos(θ/2) ≠ 0`), to krok dyskretny
przesuwa fazę modu harmonicznego dokładnie z `ϕ` na `ϕ + θ`! -/
theorem opticalYeeStep_eigenmode_one_step (dt ω θ ϕ : ℝ)
    (ne : LinkArray n) (np : PlaqWeight n) (P : LinkArray n)
    (hEig : ∀ a x, (ne a x)⁻¹ * opticalCurlB np P a x = ω ^ 2 * P a x)
    (hDisp : Real.sin (θ / 2) = ω * dt / 2)
    (hCos : Real.cos (θ / 2) ≠ 0) :
    let α : ℝ := ω / Real.cos (θ / 2)
    opticalYeeStep dt ne np
      (fun a x => Real.cos ϕ * P a x, fun a x => α * Real.sin ϕ * P a x) =
      (fun a x => Real.cos (ϕ + θ) * P a x, fun a x => α * Real.sin (ϕ + θ) * P a x) := by
  intro α
  have hhalf_coeff :
      Real.cos ϕ - (dt / 2) * (α * Real.sin ϕ) =
        Real.cos (ϕ + θ / 2) / Real.cos (θ / 2) := by
    dsimp only [α]
    rw [Real.cos_add]
    have hdt : dt / 2 * ω = Real.sin (θ / 2) := by linarith [hDisp]
    field_simp [hCos]
    linear_combination -2 * Real.sin ϕ * hdt
  have hE_coeff :
      α * Real.sin ϕ + dt * (ω ^ 2 * (Real.cos (ϕ + θ / 2) / Real.cos (θ / 2))) =
        α * Real.sin (ϕ + θ) := by
    dsimp only [α]
    have hsin_id : Real.sin (ϕ + θ) - Real.sin ϕ = 2 * Real.sin (θ / 2) * Real.cos (ϕ + θ / 2) := by
      have h1 : ϕ + θ = (ϕ + θ / 2) + θ / 2 := by ring
      have h2 : ϕ = (ϕ + θ / 2) - θ / 2 := by ring
      rw [h1, Real.sin_add]
      conv_lhs => rw [h2, Real.sin_sub]
      ring_nf
    generalize Real.cos (ϕ + θ / 2) = C at hsin_id ⊢
    field_simp [hCos]
    linear_combination -ω * C * (2 * hDisp) - ω * hsin_id
  have hA_coeff :
      Real.cos (ϕ + θ / 2) / Real.cos (θ / 2) - (dt / 2) * (α * Real.sin (ϕ + θ)) =
        Real.cos (ϕ + θ) := by
    dsimp only [α]
    have hcos_id : Real.cos (ϕ + θ / 2) =
        Real.cos (ϕ + θ) * Real.cos (θ / 2) + Real.sin (ϕ + θ) * Real.sin (θ / 2) := by
      have h1 : ϕ + θ / 2 = (ϕ + θ) - θ / 2 := by ring
      rw [h1, Real.cos_sub]
    have hdt : dt / 2 * ω = Real.sin (θ / 2) := by linarith [hDisp]
    generalize Real.cos (ϕ + θ / 2) = C at hcos_id ⊢
    field_simp [hCos]
    linear_combination 2 * hcos_id - 2 * Real.sin (ϕ + θ) * hdt
  have hAh_eq :
      (fun a x => Real.cos ϕ * P a x - dt / 2 * (α * Real.sin ϕ * P a x)) =
      fun a x => (Real.cos (ϕ + θ / 2) / Real.cos (θ / 2)) * P a x := by
    funext a x
    calc Real.cos ϕ * P a x - dt / 2 * (α * Real.sin ϕ * P a x)
        = (Real.cos ϕ - dt / 2 * (α * Real.sin ϕ)) * P a x := by ring
      _ = (Real.cos (ϕ + θ / 2) / Real.cos (θ / 2)) * P a x := by rw [hhalf_coeff]
  have hE_eq :
      (fun a x => α * Real.sin ϕ * P a x + dt * ((ne a x)⁻¹ *
        opticalCurlB np (fun b y => Real.cos ϕ * P b y - dt / 2 * (α * Real.sin ϕ * P b y)) a x)) =
      fun a x => α * Real.sin (ϕ + θ) * P a x := by
    funext a x
    rw [hAh_eq, opticalCurlB_smul,
      show (ne a x)⁻¹ * (Real.cos (ϕ + θ / 2) / Real.cos (θ / 2) * opticalCurlB np P a x) =
        Real.cos (ϕ + θ / 2) / Real.cos (θ / 2) * ((ne a x)⁻¹ * opticalCurlB np P a x) by ring,
      hEig a x]
    calc α * Real.sin ϕ * P a x + dt * (Real.cos (ϕ + θ / 2) / Real.cos (θ / 2) * (ω ^ 2 * P a x))
        = (α * Real.sin ϕ + dt * (ω ^ 2 * (Real.cos (ϕ + θ / 2) / Real.cos (θ / 2)))) * P a x := by ring
      _ = α * Real.sin (ϕ + θ) * P a x := by rw [hE_coeff]
  apply Prod.ext
  · funext a x
    unfold opticalYeeStep
    dsimp only
    have hE_pt := congrFun (congrFun hE_eq a) x
    have hA_pt := congrFun (congrFun hAh_eq a) x
    beta_reduce at hE_pt hA_pt
    rw [hE_pt, hA_pt]
    calc Real.cos (ϕ + θ / 2) / Real.cos (θ / 2) * P a x - dt / 2 * (α * Real.sin (ϕ + θ) * P a x)
        = (Real.cos (ϕ + θ / 2) / Real.cos (θ / 2) - dt / 2 * (α * Real.sin (ϕ + θ))) * P a x := by ring
      _ = Real.cos (ϕ + θ) * P a x := by rw [hA_coeff]
  · unfold opticalYeeStep
    exact hE_eq

/-- **Wielokrotna iteracja `opticalYeeStep^[k]` na modzie własnym `P` ze stanu `(P, 0)` (Bramka L6):**
po `k` krokach stan wynosi dokładnie `(cos(k θ) • P, (ω / cos(θ/2)) sin(k θ) • P)`, gdzie `sin(θ/2) = ω dt / 2`. -/
theorem opticalYeeStep_eigenmode_iter (dt ω θ : ℝ)
    (ne : LinkArray n) (np : PlaqWeight n) (P : LinkArray n)
    (hEig : ∀ a x, (ne a x)⁻¹ * opticalCurlB np P a x = ω ^ 2 * P a x)
    (hDisp : Real.sin (θ / 2) = ω * dt / 2)
    (hCos : Real.cos (θ / 2) ≠ 0) (k : ℕ) :
    let α : ℝ := ω / Real.cos (θ / 2)
    (opticalYeeStep dt ne np)^[k] (P, (0 : LinkArray n)) =
      (fun a x => Real.cos ((k : ℝ) * θ) * P a x,
       fun a x => α * Real.sin ((k : ℝ) * θ) * P a x) := by
  intro α
  induction k with
  | zero =>
    apply Prod.ext <;> funext a x <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hstep := opticalYeeStep_eigenmode_one_step dt ω θ ((k : ℝ) * θ) ne np P hEig hDisp hCos
    have hang : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [hang]
    exact hstep

/-- Fala płaska wzdłuż osi `0` o polaryzacji `a = 1` dla modu `mode : ℤ`:
`planeCosMode mode 1 x = cos(waveK0 n mode * (x 0).val)`, a dla `a ≠ 1` wynosi `0`. -/
def planeCosMode (mode : ℤ) : LinkArray n :=
  fun a x => if a = 1 then Real.cos (waveK0 n mode * ((x 0).val : ℝ)) else 0

private lemma cos_waveK0_after0 (mode : ℤ) (x : Sites n) :
    Real.cos (waveK0 n mode * ((after 0 x 0).val : ℝ)) =
      Real.cos (waveK0 n mode * ((x 0).val : ℝ) + waveK0 n mode) := by
  have hval : (after 0 x 0).val = ((x 0).val + 1) % n 0 := by
    simp [after]
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hdiv : ((x 0).val + 1 : ℕ) = ((x 0).val + 1) % n 0 + n 0 * (((x 0).val + 1) / n 0) :=
    (Nat.mod_add_div ((x 0).val + 1) (n 0)).symm
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n 0))
  have hcast : (((x 0).val + 1 : ℕ) : ℝ) =
      ((((x 0).val + 1) % n 0 : ℕ) : ℝ) + (n 0 : ℝ) * ((((x 0).val + 1) / n 0 : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  let q : ℤ := mode * ((((x 0).val + 1) / n 0 : ℕ) : ℤ)
  have harg :
      waveK0 n mode * ((x 0).val : ℝ) + waveK0 n mode =
        waveK0 n mode * ((((x 0).val + 1) % n 0 : ℕ) : ℝ) + (q : ℝ) * (2 * Real.pi) := by
    have h1 : waveK0 n mode * ((x 0).val : ℝ) + waveK0 n mode =
        waveK0 n mode * (((x 0).val + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, hcast, mul_add]
    congr 1
    dsimp only [q]
    unfold waveK0
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp [hn0]
  rw [hval, harg, Real.cos_add_int_mul_two_pi]

private lemma cos_waveK0_before0 (mode : ℤ) (x : Sites n) :
    Real.cos (waveK0 n mode * ((before 0 x 0).val : ℝ)) =
      Real.cos (waveK0 n mode * ((x 0).val : ℝ) - waveK0 n mode) := by
  have hpos : 0 < n 0 := NeZero.pos (n 0)
  have hn0 : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n 0))
  have hval : (before 0 x 0).val = ((x 0).val + n 0 - 1) % n 0 := by
    simp [before]
    rw [Fin.val_sub, Fin.val_one']
    rcases Nat.lt_or_ge 1 (n 0) with h | h
    · rw [Nat.mod_eq_of_lt h]
      congr 1
      omega
    · have h1 : n 0 = 1 := by have := NeZero.pos (n 0); omega
      have hm : ∀ m : ℕ, m % n 0 = 0 := fun m => by rw [h1, Nat.mod_one]
      rw [hm, hm]
  have hdiv : ((x 0).val + n 0 - 1 : ℕ) =
      ((x 0).val + n 0 - 1) % n 0 + n 0 * (((x 0).val + n 0 - 1) / n 0) :=
    (Nat.mod_add_div _ (n 0)).symm
  have hcast : ((x 0).val : ℝ) + (n 0 : ℝ) - 1 =
      ((((x 0).val + n 0 - 1) % n 0 : ℕ) : ℝ) + (n 0 : ℝ) * ((((x 0).val + n 0 - 1) / n 0 : ℕ) : ℝ) := by
    have hge : 1 ≤ (x 0).val + n 0 := by omega
    have hnat : ((x 0).val + n 0 - 1 : ℕ) + 1 = (x 0).val + n 0 := Nat.sub_add_cancel hge
    have hreal : ((((x 0).val + n 0 - 1 : ℕ) : ℝ)) + 1 = ((x 0).val : ℝ) + (n 0 : ℝ) := by
      exact_mod_cast hnat
    have hdivR : ((((x 0).val + n 0 - 1 : ℕ) : ℝ)) =
        ((((x 0).val + n 0 - 1) % n 0 : ℕ) : ℝ) + (n 0 : ℝ) * ((((x 0).val + n 0 - 1) / n 0 : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    linarith
  let q : ℤ := mode * (1 - ((((x 0).val + n 0 - 1) / n 0 : ℕ) : ℤ))
  have harg :
      waveK0 n mode * ((((x 0).val + n 0 - 1) % n 0 : ℕ) : ℝ) =
        (waveK0 n mode * ((x 0).val : ℝ) - waveK0 n mode) + (q : ℝ) * (2 * Real.pi) := by
    have hrem : ((((x 0).val + n 0 - 1) % n 0 : ℕ) : ℝ) =
        ((x 0).val : ℝ) - 1 + (n 0 : ℝ) * (1 - ((((x 0).val + n 0 - 1) / n 0 : ℕ) : ℝ)) := by
      linarith
    rw [hrem, mul_add]
    have hfirst : waveK0 n mode * (((x 0).val : ℝ) - 1) =
        waveK0 n mode * ((x 0).val : ℝ) - waveK0 n mode := by ring
    rw [hfirst]
    congr 1
    dsimp only [q]
    unfold waveK0
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast]
    field_simp [hn0]
  rw [hval, harg, Real.cos_add_int_mul_two_pi]

/-- **Fala płaska `planeCosMode mode` jest dokładnym modem własnym operatora `n₀⁻¹ · opticalCurlB n₀`:**
dla każdego jednorodnego ośrodka `n₀ > 0` wartość własna wynosi dokładnie `(waveOmega0 n mode / n₀)²`
(łączenie z `opticalYeeStep_eigenmode_iter` daje pełną dyspersję leapfrog Bramki L6). -/
theorem planeCosMode_eigenmode {n₀ : ℝ} (hn₀ : 0 < n₀) (mode : ℤ) (a : Fin 3) (x : Sites n) :
    n₀⁻¹ * opticalCurlB (fun _ _ _ => n₀) (planeCosMode (n := n) mode) a x =
      (waveOmega0 n mode / n₀) ^ 2 * planeCosMode (n := n) mode a x := by
  have ha0 (b : Fin 3) (hb : b ≠ 0) (y : Sites n) : after b y 0 = y 0 := by
    simp [after, Function.update_of_ne (Ne.symm hb)]
  have hb0 (b : Fin 3) (hb : b ≠ 0) (y : Sites n) : before b y 0 = y 0 := by
    simp [before, Function.update_of_ne (Ne.symm hb)]
  have hflux_val (c b : Fin 3) (y : Sites n) :
      flux (planeCosMode (n := n) mode) c b y =
        if c = 1 ∧ b = 0 then
          Real.cos (waveK0 n mode * ((y 0).val : ℝ)) - Real.cos (waveK0 n mode * ((after 0 y 0).val : ℝ))
        else if c = 0 ∧ b = 1 then
          Real.cos (waveK0 n mode * ((after 0 y 0).val : ℝ)) - Real.cos (waveK0 n mode * ((y 0).val : ℝ))
        else 0 := by
    unfold flux planeCosMode
    fin_cases c <;> fin_cases b <;>
      simp [ha0 1 (by decide), ha0 2 (by decide)]
  unfold opticalCurlB
  fin_cases a
  · -- a = 0: flux (0, 1) depends only on y 0, and before 1 preserves y 0 => cancels!
    have hab : after 0 (before 1 x) 0 = after 0 x 0 := by simp [after, before]
    simp only [planeCosMode, Fin.sum_univ_three, hflux_val, Fin.isValue,
      hb0 1 (by decide), hb0 2 (by decide)]
    simp [hab]
  · -- a = 1: only b = 0 contributes!
    have htrig :
        2 * Real.cos (waveK0 n mode * ((x 0).val : ℝ)) -
          Real.cos (waveK0 n mode * ((x 0).val : ℝ) + waveK0 n mode) -
          Real.cos (waveK0 n mode * ((x 0).val : ℝ) - waveK0 n mode) =
        (waveOmega0 n mode) ^ 2 * Real.cos (waveK0 n mode * ((x 0).val : ℝ)) := by
      rw [Real.cos_add, Real.cos_sub]
      unfold waveOmega0
      have hdouble : 1 - Real.cos (waveK0 n mode) = 2 * (Real.sin (waveK0 n mode / 2)) ^ 2 := by
        have hc := Real.cos_two_mul' (waveK0 n mode / 2)
        have hs := Real.sin_sq_add_cos_sq (waveK0 n mode / 2)
        rw [show 2 * (waveK0 n mode / 2) = waveK0 n mode by ring] at hc
        nlinarith
      linear_combination 2 * Real.cos (waveK0 n mode * ((x 0).val : ℝ)) * hdouble
    have hb1 : before 1 x 0 = x 0 := hb0 1 (by decide) x
    have hb2 : before 2 x 0 = x 0 := hb0 2 (by decide) x
    have hab1 : after 0 (before 1 x) 0 = after 0 x 0 := by simp [after, before]
    have hab2 : after 0 (before 2 x) 0 = after 0 x 0 := by simp [after, before]
    simp (config := { decide := true }) only [planeCosMode, Fin.sum_univ_three, hflux_val, Fin.isValue,
      after_before, Fin.mk_one, true_and, false_and, ite_true, ite_false,
      hb1, hb2, hab1, hab2, sub_self, add_zero]
    rw [cos_waveK0_after0, cos_waveK0_before0]
    have hn0ne : n₀ ≠ 0 := hn₀.ne'
    generalize Real.cos (waveK0 n mode * ((x 0).val : ℝ) + waveK0 n mode) = cp at htrig ⊢
    generalize Real.cos (waveK0 n mode * ((x 0).val : ℝ) - waveK0 n mode) = cm at htrig ⊢
    field_simp [hn0ne]
    linarith [htrig]
  · -- a = 2: identically 0
    simp only [planeCosMode, Fin.sum_univ_three, hflux_val, Fin.isValue]
    simp

end DiscreteOpticalLattice

/-! ### 4. Kratowa poprawka opóźnienia grupowego Shapiro: `sec³(k₀/2)` vs `sec(k₀/2)` (Protokół 66 §4) -/

/-- Powolność grupowa `1 / v_g` na kracie 1D w ośrodku jednorodnym przy stałym `k₀` (`L7a`):
`v_g = (1/n) cos(k₀/2) ⇒ 1/v_g = n / cos(k₀/2)`. -/
def latticeGroupSlownessHom (k₀ n : ℝ) : ℝ :=
  n / Real.cos (k₀ / 2)

/-- Powolność grupowa `1 / v_g` na kracie 1D przy stałej częstości `ω = 2 sin(k₀/2)`
(pakiet wchodzący z próżni `n = 1` w ośrodek `n`, opóźnienie Shapiro `L7b`):
`sin(k(n)/2) = n sin(k₀/2) ⇒ 1/v_g = n / √(1 - n² sin²(k₀/2))`. -/
def latticeGroupSlownessShapiro (k₀ n : ℝ) : ℝ :=
  n / Real.sqrt (1 - n ^ 2 * (Real.sin (k₀ / 2)) ^ 2)

/-- W reżimie stałego `k₀` (ośrodek jednorodny `L7a`) pochodna powolności grupowej w `n = 1`
wynosi dokładnie `sec(k₀/2) = (cos(k₀/2))⁻¹`. -/
theorem latticeGroupSlownessHom_hasDerivAt_one (k₀ : ℝ) :
    HasDerivAt (latticeGroupSlownessHom k₀) ((Real.cos (k₀ / 2))⁻¹) 1 := by
  unfold latticeGroupSlownessHom
  simpa [div_eq_mul_inv] using (hasDerivAt_id (1 : ℝ)).div_const (Real.cos (k₀ / 2))

/-- **Kratowa poprawka opóźnienia Shapiro dla pakietu wchodzącego z próżni (`L7b`, Protokół 66 §4):**
przy stałej częstości `ω = 2 sin(k₀/2)` pochodna powolności grupowej w `n = 1` wynosi
DOKŁADNIE `sec³(k₀/2) = ((cos(k₀/2))³)⁻¹` (a nie `sec(k₀/2)`!). -/
theorem latticeGroupSlownessShapiro_hasDerivAt_one {k₀ : ℝ} (hc : 0 < Real.cos (k₀ / 2)) :
    HasDerivAt (latticeGroupSlownessShapiro k₀) (((Real.cos (k₀ / 2)) ^ 3)⁻¹) 1 := by
  have hsc : 1 - (1 : ℝ) ^ 2 * (Real.sin (k₀ / 2)) ^ 2 = (Real.cos (k₀ / 2)) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (k₀ / 2)]
  have hrad_pos : 0 < 1 - (1 : ℝ) ^ 2 * (Real.sin (k₀ / 2)) ^ 2 := by
    rw [hsc]; positivity
  have hsqrt_val : Real.sqrt (1 - (1 : ℝ) ^ 2 * (Real.sin (k₀ / 2)) ^ 2) = Real.cos (k₀ / 2) := by
    rw [hsc, Real.sqrt_sq hc.le]
  have hinner : HasDerivAt (fun n : ℝ => 1 - n ^ 2 * (Real.sin (k₀ / 2)) ^ 2)
      (-(2 * (Real.sin (k₀ / 2)) ^ 2)) 1 := by
    have hsq : HasDerivAt (fun n : ℝ => n ^ 2) (2 * (1 : ℝ) ^ (2 - 1)) 1 := hasDerivAt_pow 2 1
    have hmul := hsq.mul_const ((Real.sin (k₀ / 2)) ^ 2)
    have hsub := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hmul
    refine hsub.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun n : ℝ => Real.sqrt (1 - n ^ 2 * (Real.sin (k₀ / 2)) ^ 2))
      ((-(2 * (Real.sin (k₀ / 2)) ^ 2)) / (2 * Real.sqrt (1 - (1 : ℝ) ^ 2 * (Real.sin (k₀ / 2)) ^ 2))) 1 :=
    hinner.sqrt hrad_pos.ne'
  have hdiv := (hasDerivAt_id (1 : ℝ)).div hsqrt (by rw [hsqrt_val]; exact hc.ne')
  unfold latticeGroupSlownessShapiro
  refine hdiv.congr_deriv ?_
  rw [hsqrt_val]
  have hs := Real.sin_sq_add_cos_sq (k₀ / 2)
  simp only [id]
  field_simp [hc.ne']
  nlinarith

/-- Dla każdego niezerowego wektora falowego (`0 < cos(k₀/2)` i `sin(k₀/2) ≠ 0`) czynnik Shapiro
`sec³(k₀/2)` jest ściśle większy niż czynnik ośrodka jednorodnego `sec(k₀/2)`. -/
theorem shapiro_lattice_factor_gt_hom {k₀ : ℝ}
    (hc : 0 < Real.cos (k₀ / 2)) (hs : Real.sin (k₀ / 2) ≠ 0) :
    (Real.cos (k₀ / 2))⁻¹ < ((Real.cos (k₀ / 2)) ^ 3)⁻¹ := by
  have hlt1 : Real.cos (k₀ / 2) < 1 := by
    have hsq := Real.sin_sq_add_cos_sq (k₀ / 2)
    have hsp : 0 < (Real.sin (k₀ / 2)) ^ 2 := sq_pos_of_ne_zero hs
    nlinarith
  have hcube : (Real.cos (k₀ / 2)) ^ 3 < Real.cos (k₀ / 2) := by
    have hsq : (Real.cos (k₀ / 2)) ^ 2 < 1 := by nlinarith
    nlinarith
  exact inv_strictAnti₀ (pow_pos hc 3) hcube

#print axioms opticalIndex_nordstrom_eq_one
#print axioms opticalSpeed_nordstrom_eq_one
#print axioms opticalIndex_sq_sub_linear_sq
#print axioms opticalIndex_sub_linear_abs_le
#print axioms shadowEnergy_eq_opticalEnergy_sub_curl
#print axioms opticalYeeStep_shadowEnergy_exact
#print axioms opticalYeeStep_eigenmode_one_step
#print axioms opticalYeeStep_eigenmode_iter
#print axioms planeCosMode_eigenmode
#print axioms latticeGroupSlownessHom_hasDerivAt_one
#print axioms latticeGroupSlownessShapiro_hasDerivAt_one
#print axioms shapiro_lattice_factor_gt_hom

end SeedCore.L5_DiscreteOpticalInvariants
