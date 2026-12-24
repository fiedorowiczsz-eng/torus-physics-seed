import SeedCore.L5_CFLInstabilityAndNonlinearFermat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# SeedCore.L5_UnifiedEYMHPlebanski — Kontinuowy most Plebańskiego `ε = μ = ψ²/α`, izotropowy Schwarzschild (`Δψ = 0`, `Δ(αψ) = 0`, `γ_PPN → 1`, współczynnik `7/4` i parzysta część `ln n`) oraz sektor EYMH/Bogomolny/BPS

Fala 23 — formalna baza pod **Kierunek C (Etap 5B: unifikacja monopola EYMH i optyki Plebańskiego)**,
uwzględniająca wszystkie uwagi audytowe z §5.2 i §6 raportu 78 (`78_RAPORT_FALA22_CFL_INSTABILITY_FERMAT.txt`):

1. **Kontinuowa tożsamość Plebańskiego w statycznej metryce izotropowej `ds² = -α² dt² + ψ⁴ δ_{ij} dx^i dx^j`:**
   - `isoMetricDetSqrt α ψ := α * ψ ^ 6`, `plebanskiEps α ψ := √(-g) (-g^{00}) g^{ii}`,
     `plebanskiMuInv α ψ := √(-g) g^{ii} g^{jj}`, `isoOpticalIndex α ψ := ψ ^ 2 / α`.
   - `plebanski_constitutive_exact`: dla `α ≠ 0, ψ ≠ 0` zachodzi dokładnie
     `ε = n_iso = ψ²/α`, `μ⁻¹ = n_iso⁻¹ = α/ψ²` i `ε · μ⁻¹ = 1`.
   - Uwaga metodologiczna (§6 raportu 78): to ścisła tożsamość w kontinuum; `opticalYeeStep` z `ne = np = ψ²/α`
     jest jej dyskretyzacją kratową, a foton z projekcji abelowej wzdłuż `n = Φ/|Φ|` spełnia swobodne równania
     Maxwella poza rdzeniem monopola (`D_μ n = 0`).
2. **Izotropowy Schwarzschild: harmoniczność 3D (`Δψ = 0`, `Δ(αψ) = 0`), wyłonione `γ_PPN → 1`, rozwinięcie 2. rzędu (`7/4`) i nieliniowe ugięcie Fermata:**
   - `schwPsi M ρ := 1 + M / (2 * ρ)`, `schwAlpha M ρ := (1 - M / (2 * ρ)) / (1 + M / (2 * ρ))`,
     `schwIndex M ρ := isoOpticalIndex (schwAlpha M ρ) (schwPsi M ρ)`.
   - `inv_r_cart3_harmonic`: dla `r = √(x² + y² + z²) > 0` pełny kartezjański 3D laplasjan `∂_x²(1/r) + ∂_y²(1/r) + ∂_z²(1/r) = 0`
     (stąd `ψ` i `α ψ = 1 - M/(2r)` spełniają statyczne równania próżniowe w cechowaniu izotropowym; sama redukcja
     równań Einsteina `R_{μν} = 0` do `Δψ = 0, Δ(αψ) = 0` pozostaje jawnym założeniem kontinuowym).
   - `schw_radial_harmonic`: radialne równanie Laplace'a `d/dρ (ρ² f'(ρ)) = 0` dla `schwPsi M` i `fun ρ => schwAlpha M ρ * schwPsi M ρ`.
   - `schwIndex_explicit`: `schwIndex M ρ = (1 + M / (2 * ρ)) ^ 3 / (1 - M / (2 * ρ))`.
   - `schw_ppn_gamma_exact` i `schw_ppn_gamma_tendsto`: `(ψ² - 1) / (1 - α) = (1 + M/(2ρ))(1 + M/(4ρ)) → 1`.
   - `schwIndex_second_order_exact`: ścisłe rozwinięcie `schwIndex M ρ - (1 + 2u + (7/4)u²) = u³ / (1 - u/2)`
     dla `u = M/ρ` (odróżnia dokładnego Schwarzschilda `7/4` od modelu `opticalIndex 1` ze współczynnikiem `2`, §5.2).
   - `log_schwIndex_even_part_neg`: dla `0 < |M| < 2 ρ` zachodzi `log(schwIndex M ρ) + log(schwIndex (-M) ρ) = 2 log(1 - (M/(2ρ))²) < 0`
     (formalizacja §5.2 raportu 78: w dokładnym Schwarzschildzie `ln n` ma ściśle niezerową część parzystą).
   - `schwIndex_radial_hasDerivAt` i `fermat_ray_schwIndex_bends_toward_mass`: podstawienie dokładnego `schwIndex`
     do `IsFermatSphericalRay` daje ścisłe przyciąganie ku masie w każdym punkcie poza horyzontem `M < 2r`.
3. **Sektor EYMH (równania Breitenlohnera–Forgácsa–Maisona z Etapu 5B) + ścisła nierówność Bogomolnego i rozwiązanie BPS:**
   - `bfmMassDeriv_nonneg` i `bfmMass_monotone`: monotoniczność masy grawitującej `μ'(r) ≥ 0` dla `αG ≥ 0, λ ≥ 0, N ≥ 0`.
   - `bfmLogADeriv_nonneg` i `bfm_core_redshift`: monotoniczność `log A` wymusza dylatację czasu `A(r) ≤ 1`
     i `lapse(r) = A(r) √N(r) ≤ 1` w rdzeniu grawitującego monopola.
   - `bogomolny_radial_identity` i `bogomolny_radial_ge_deriv`: dokładne dopełnienie do kwadratów Bogomolnego
     dla płaskiego monopola (`λ = 0`) z równością dokładnie na równaniach BPS 1. rzędu.
   - `bps_first_order_eqs` i `bps_saturates_bogomolny`: ścisła weryfikacja, że analityczne rozwiązanie
     Prasada–Sommerfielda `bpsW r = r / sinh r`, `bpsH r = cosh r / sinh r - 1 / r` spełnia równania BPS
     i wysyca granicę Bogomolnego w każdym `r > 0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_UnifiedEYMHPlebanski

open Real Filter
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_CFLInstabilityAndNonlinearFermat

/-! ### 1. Kontinuowa tożsamość Plebańskiego w statycznej metryce izotropowej -/

/-- Pierwiastek z wyznacznika statycznej metryki izotropowej `ds² = -α² dt² + ψ⁴ δ_{ij} dx^i dx^j`:
`√(-g) = α ψ⁶`. -/
def isoMetricDetSqrt (α ψ : ℝ) : ℝ := α * ψ ^ 6

/-- Przenikalność elektryczna Plebańskiego w metryce izotropowej: `ε = √(-g) (-g^{00}) g^{ii} = α ψ⁶ · α⁻² · ψ⁻⁴`. -/
def plebanskiEps (α ψ : ℝ) : ℝ := isoMetricDetSqrt α ψ * (α ^ 2)⁻¹ * (ψ ^ 4)⁻¹

/-- Odwrotność przenikalności magnetycznej Plebańskiego: `μ⁻¹ = √(-g) g^{ii} g^{jj} = α ψ⁶ · ψ⁻⁴ · ψ⁻⁴`. -/
def plebanskiMuInv (α ψ : ℝ) : ℝ := isoMetricDetSqrt α ψ * (ψ ^ 4)⁻¹ * (ψ ^ 4)⁻¹

/-- Współczynnik załamania indukowany przez metrykę izotropową: `n_iso(α, ψ) = ψ² / α`. -/
def isoOpticalIndex (α ψ : ℝ) : ℝ := ψ ^ 2 / α

/-- **Kontinuowa tożsamość konstytutywna Plebańskiego dla metryki izotropowej:**
dla `α ≠ 0` i `ψ ≠ 0` równania Maxwella w zakrzywionej statycznej metryce izotropowej są
ściśle równoważne ośrodkowi o `ε = μ = ψ² / α = isoOpticalIndex α ψ` oraz dopasowanej impedancji `ε · μ⁻¹ = 1`. -/
theorem plebanski_constitutive_exact {α ψ : ℝ} (hα : α ≠ 0) (hψ : ψ ≠ 0) :
    plebanskiEps α ψ = isoOpticalIndex α ψ ∧
    plebanskiMuInv α ψ = (isoOpticalIndex α ψ)⁻¹ ∧
    plebanskiEps α ψ * plebanskiMuInv α ψ = 1 := by
  unfold plebanskiEps plebanskiMuInv isoMetricDetSqrt isoOpticalIndex
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hα, hψ]
  · field_simp [hα, hψ]
  · field_simp [hα, hψ]

/-! ### 2. Izotropowy Schwarzschild: harmoniczność 3D, `γ_PPN → 1`, rozwinięcie `7/4` i krzywizna Fermata -/

/-- Czynnik konforemny izotropowej metryki Schwarzschilda: `ψ(M, ρ) = 1 + M / (2 ρ)`. -/
def schwPsi (M ρ : ℝ) : ℝ := 1 + M / (2 * ρ)

/-- Funkcja upływu czasu izotropowej metryki Schwarzschilda: `α(M, ρ) = (1 - M / (2 ρ)) / (1 + M / (2 ρ))`. -/
def schwAlpha (M ρ : ℝ) : ℝ := (1 - M / (2 * ρ)) / (1 + M / (2 * ρ))

/-- Dokładny współczynnik załamania Plebańskiego dla izotropowej metryki Schwarzschilda:
`schwIndex M ρ = ψ² / α`. -/
def schwIndex (M ρ : ℝ) : ℝ := isoOpticalIndex (schwAlpha M ρ) (schwPsi M ρ)

/-- Ścisła druga pochodna cząstkowa potencjału `1 / √(x² + y² + z²)` po pierwszej zmiennej. -/
private lemma inv_r_second_deriv_x {x y z : ℝ} (hr : 0 < Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) :
    let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2))⁻¹) (-x / r ^ 3) x ∧
    HasDerivAt (fun t : ℝ => -t / (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) ^ 3)
      ((3 * x ^ 2 - r ^ 2) / r ^ 5) x := by
  intro r
  have hr2_pos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := by
    have hsq : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [sq_pos_of_pos hr]
  have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2 + z ^ 2) (2 * x) x := by
    have h1 := ((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const (z ^ 2)
    refine h1.congr_deriv ?_; ring
  have hrad : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) (x / r) x := by
    have h1 := hinner.sqrt hr2_pos.ne'
    refine h1.congr_deriv ?_
    change 2 * x / (2 * r) = x / r
    field_simp [hr.ne']
  refine ⟨?_, ?_⟩
  · have h1 := hrad.inv hr.ne'
    refine h1.congr_deriv ?_
    change -(x / r) / r ^ 2 = -x / r ^ 3
    field_simp [hr.ne']
  · have hcube : HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) ^ 3)
        (3 * r ^ 2 * (x / r)) x := by
      have h1 := hrad.pow 3
      refine h1.congr_deriv ?_
      change 3 * r ^ (3 - 1) * (x / r) = 3 * r ^ 2 * (x / r)
      norm_num
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have hdiv := hneg.div hcube (pow_ne_zero 3 hr.ne')
    refine hdiv.congr_deriv ?_
    change (-1 * r ^ 3 - -x * (3 * r ^ 2 * (x / r))) / (r ^ 3) ^ 2 = (3 * x ^ 2 - r ^ 2) / r ^ 5
    field_simp [hr.ne']
    ring

/-- **Kartezjańska harmoniczność 3D potencjału `1 / r` (`Δ(1/r) = 0` dla `r > 0`, §6 raportu 78):**
bezpośrednio dowodzi, że `ψ(x,y,z) = 1 + M/(2r)` i `(αψ)(x,y,z) = 1 - M/(2r)` spełniają
trójwymiarowe równanie Laplace'a `∂_x² f + ∂_y² f + ∂_z² f = 0` poza początkiem układu. -/
theorem inv_r_cart3_harmonic {x y z : ℝ} (hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    let d2x : ℝ := (3 * x ^ 2 - r ^ 2) / r ^ 5
    let d2y : ℝ := (3 * y ^ 2 - r ^ 2) / r ^ 5
    let d2z : ℝ := (3 * z ^ 2 - r ^ 2) / r ^ 5
    HasDerivAt (fun t : ℝ => -t / (Real.sqrt (t ^ 2 + y ^ 2 + z ^ 2)) ^ 3) d2x x ∧
    HasDerivAt (fun t : ℝ => -t / (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) ^ 3) d2y y ∧
    HasDerivAt (fun t : ℝ => -t / (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ 3) d2z z ∧
    d2x + d2y + d2z = 0 := by
  intro r d2x d2y d2z
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hrx := (inv_r_second_deriv_x hr).2
  have hry : HasDerivAt (fun t : ℝ => -t / (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) ^ 3) d2y y := by
    have hpos_y : 0 < y ^ 2 + x ^ 2 + z ^ 2 := by linarith
    have h1 := (inv_r_second_deriv_x (x := y) (y := x) (z := z) (Real.sqrt_pos.mpr hpos_y)).2
    have hEq : (fun t : ℝ => -t / (Real.sqrt (t ^ 2 + x ^ 2 + z ^ 2)) ^ 3) =
        fun t : ℝ => -t / (Real.sqrt (x ^ 2 + t ^ 2 + z ^ 2)) ^ 3 := by
      funext t; congr 3; ring
    have hr_eq : Real.sqrt (y ^ 2 + x ^ 2 + z ^ 2) = r := by
      dsimp only [r]; congr 1; ring
    rw [hEq, hr_eq] at h1
    exact h1
  have hrz : HasDerivAt (fun t : ℝ => -t / (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ 3) d2z z := by
    have hpos_z : 0 < z ^ 2 + x ^ 2 + y ^ 2 := by linarith
    have h1 := (inv_r_second_deriv_x (x := z) (y := x) (z := y) (Real.sqrt_pos.mpr hpos_z)).2
    have hEq : (fun t : ℝ => -t / (Real.sqrt (t ^ 2 + x ^ 2 + y ^ 2)) ^ 3) =
        fun t : ℝ => -t / (Real.sqrt (x ^ 2 + y ^ 2 + t ^ 2)) ^ 3 := by
      funext t; congr 3; ring
    have hr_eq : Real.sqrt (z ^ 2 + x ^ 2 + y ^ 2) = r := by
      dsimp only [r]; congr 1; ring
    rw [hEq, hr_eq] at h1
    exact h1
  refine ⟨hrx, hry, hrz, ?_⟩
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  dsimp only [d2x, d2y, d2z]
  field_simp [hr.ne']
  linarith [hr2]

/-- **Radialna harmoniczność `ψ = 1 + M/(2ρ)` i `α ψ = 1 - M/(2ρ)` (`(ρ² f')' = 0`):**
bezpośrednie równania statycznej próżni Einsteina w cechowaniu izotropowym (§6 raportu 78). -/
theorem schw_radial_harmonic (M : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (schwPsi M) (-M / (2 * ρ ^ 2)) ρ ∧
    HasDerivAt (fun r : ℝ => 1 - M / (2 * r)) (M / (2 * ρ ^ 2)) ρ ∧
    (∀ r : ℝ, r ≠ 0 → r ^ 2 * (-M / (2 * r ^ 2)) = -M / 2) ∧
    (∀ r : ℝ, r ≠ 0 → r ^ 2 * (M / (2 * r ^ 2)) = M / 2) ∧
    (∀ r : ℝ, 1 + M / (2 * r) ≠ 0 → schwAlpha M r * schwPsi M r = 1 - M / (2 * r)) := by
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero (by norm_num) hρ
  have hdiv : HasDerivAt (fun r : ℝ => M / (2 * r)) (-M / (2 * ρ ^ 2)) ρ := by
    have h2r : HasDerivAt (fun r : ℝ => 2 * r) 2 ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 : ℝ)
    have h1 := (hasDerivAt_const ρ M).div h2r h2ρ
    refine h1.congr_deriv ?_
    field_simp [hρ]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold schwPsi
    have h1 := (hasDerivAt_const ρ (1 : ℝ)).add hdiv
    refine h1.congr_deriv ?_; ring
  · have h1 := (hasDerivAt_const ρ (1 : ℝ)).sub hdiv
    refine h1.congr_deriv ?_; ring
  · intro r hr; field_simp [hr]
  · intro r hr; field_simp [hr]
  · intro r hne
    unfold schwAlpha schwPsi
    exact div_mul_cancel₀ _ hne

/-- Jawna postać dokładnego współczynnika załamania Schwarzschilda `n = (1 + M/(2ρ))³ / (1 - M/(2ρ))`. -/
theorem schwIndex_explicit (M ρ : ℝ) :
    schwIndex M ρ = (1 + M / (2 * ρ)) ^ 3 / (1 - M / (2 * ρ)) := by
  unfold schwIndex isoOpticalIndex schwAlpha schwPsi
  rw [div_div_eq_mul_div]
  congr 1

/-- **Wyłonione `γ_PPN = 1` z izotropowej metryki Schwarzschilda (bez zewnętrznego parametru `γ`):**
dokładna tożsamość `(ψ² - 1) / (1 - α) = (1 + M/(2ρ))(1 + M/(4ρ))` oraz granica `→ 1` przy `ρ → +∞`. -/
theorem schw_ppn_gamma_exact {M ρ : ℝ} (hM : M ≠ 0) (hρ : ρ ≠ 0) (hpos : 1 + M / (2 * ρ) ≠ 0) :
    ((schwPsi M ρ) ^ 2 - 1) / (1 - schwAlpha M ρ) =
      (1 + M / (2 * ρ)) * (1 + M / (4 * ρ)) := by
  unfold schwPsi schwAlpha
  have hpos' : 2 * ρ + M ≠ 0 := by
    intro h
    apply hpos
    rw [show M = -(2 * ρ) by linarith, neg_div, div_self (mul_ne_zero two_ne_zero hρ)]
    ring
  have hden : 1 - (1 - M / (2 * ρ)) / (1 + M / (2 * ρ)) = (M / ρ) / (1 + M / (2 * ρ)) := by
    field_simp [hρ, hpos']
    ring
  rw [hden]
  have hMρ : M / ρ ≠ 0 := div_ne_zero hM hρ
  field_simp [hρ, hpos, hMρ]
  ring

theorem schw_ppn_gamma_tendsto {M : ℝ} (hM : M ≠ 0) :
    Tendsto (fun ρ : ℝ => ((schwPsi M ρ) ^ 2 - 1) / (1 - schwAlpha M ρ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun ρ : ℝ => 1 + M / (2 * ρ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have h2 : Tendsto (fun ρ : ℝ => 1 + M / (4 * ρ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)))
  rw [add_zero] at h1 h2
  have hprod : Tendsto (fun ρ : ℝ => (1 + M / (2 * ρ)) * (1 + M / (4 * ρ))) atTop (nhds 1) := by
    simpa only [mul_one] using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (|M| / 2 + 1)] with ρ hρ
  have hρ_pos : 0 < ρ := by linarith [abs_nonneg M]
  have hpos : 1 + M / (2 * ρ) ≠ 0 := by
    have hlt : |M / (2 * ρ)| < 1 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * ρ), div_lt_one (by linarith : (0 : ℝ) < 2 * ρ)]
      linarith
    have hge := neg_abs_le (M / (2 * ρ))
    linarith
  exact (schw_ppn_gamma_exact hM hρ_pos.ne' hpos).symm

/-- **Dokładne rozwinięcie 2. rzędu dla izotropowego Schwarzschilda (współczynnik `7/4` vs `2` w `opticalIndex 1`, §5.2):**
dla `u = M/ρ` i `1 - M/(2ρ) ≠ 0` zachodzi ściśle:
`schwIndex M ρ - (1 + 2 (M/ρ) + (7/4)(M/ρ)²) = (M/ρ)³ / (1 - M/(2ρ))`. -/
theorem schwIndex_second_order_exact {M ρ : ℝ} (hρ : ρ ≠ 0) (hden : 1 - M / (2 * ρ) ≠ 0) :
    schwIndex M ρ - (1 + 2 * (M / ρ) + (7 / 4 : ℝ) * (M / ρ) ^ 2) =
      (M / ρ) ^ 3 / (1 - M / (2 * ρ)) := by
  have hden' : 2 * ρ - M ≠ 0 := by
    intro h
    apply hden
    rw [show M = 2 * ρ by linarith, div_self (mul_ne_zero two_ne_zero hρ)]
    ring
  rw [schwIndex_explicit]
  field_simp [hρ, hden']
  ring

/-- **Ścisła niezerowość części parzystej `ln(schwIndex)` (§5.2 raportu 78):**
w przeciwieństwie do modelu `opticalIndex 1` (`log_opticalIndex_gr_odd`), dla dokładnej izotropowej
metryki Schwarzschilda i `0 < |M| < 2 ρ` (`ρ > 0`) zachodzi
`log(schwIndex M ρ) + log(schwIndex (-M) ρ) = 2 * log(1 - (M/(2ρ))²) < 0`. -/
theorem log_schwIndex_even_part_neg {M ρ : ℝ} (hρ : 0 < ρ) (hM : M ≠ 0) (hOut : |M| < 2 * ρ) :
    Real.log (schwIndex M ρ) + Real.log (schwIndex (-M) ρ) =
      2 * Real.log (1 - (M / (2 * ρ)) ^ 2) ∧
    Real.log (schwIndex M ρ) + Real.log (schwIndex (-M) ρ) < 0 := by
  have hx_abs : |M / (2 * ρ)| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * ρ), div_lt_one (by linarith : (0 : ℝ) < 2 * ρ)]
    exact hOut
  have hx_lt1 : M / (2 * ρ) < 1 := (abs_lt.mp hx_abs).2
  have hx_gt : -1 < M / (2 * ρ) := (abs_lt.mp hx_abs).1
  have hp_pos : 0 < 1 + M / (2 * ρ) := by linarith
  have hm_pos : 0 < 1 - M / (2 * ρ) := by linarith
  have h1_pos : 0 < schwIndex M ρ := by
    rw [schwIndex_explicit]; exact div_pos (pow_pos hp_pos 3) hm_pos
  have h2_pos : 0 < schwIndex (-M) ρ := by
    rw [schwIndex_explicit]
    have ha : 1 + -M / (2 * ρ) = 1 - M / (2 * ρ) := by ring
    have hb : 1 - -M / (2 * ρ) = 1 + M / (2 * ρ) := by ring
    rw [ha, hb]
    exact div_pos (pow_pos hm_pos 3) hp_pos
  have hprod : schwIndex M ρ * schwIndex (-M) ρ = (1 - (M / (2 * ρ)) ^ 2) ^ 2 := by
    rw [schwIndex_explicit, schwIndex_explicit]
    have ha : 1 + -M / (2 * ρ) = 1 - M / (2 * ρ) := by ring
    have hb : 1 - -M / (2 * ρ) = 1 + M / (2 * ρ) := by ring
    rw [ha, hb]
    field_simp [hp_pos.ne', hm_pos.ne']
    ring
  have h1mx2_pos : 0 < 1 - (M / (2 * ρ)) ^ 2 := by nlinarith
  have h1mx2_lt1 : 1 - (M / (2 * ρ)) ^ 2 < 1 := by
    have hsq_pos : 0 < (M / (2 * ρ)) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hM (by linarith))
    linarith
  have hEq : Real.log (schwIndex M ρ) + Real.log (schwIndex (-M) ρ) =
      2 * Real.log (1 - (M / (2 * ρ)) ^ 2) := by
    rw [← Real.log_mul h1_pos.ne' h2_pos.ne', hprod, Real.log_pow]
    push_cast
    rfl
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hneg : Real.log (1 - (M / (2 * ρ)) ^ 2) < 0 := Real.log_neg h1mx2_pos h1mx2_lt1
  linarith

/-- Ścisła pochodna radialna dokładnego współczynnika załamania Schwarzschilda `schwIndex M`. -/
def schwIndexRadialDeriv (M ρ : ℝ) : ℝ :=
  -(M / ρ ^ 2) * (1 + M / (2 * ρ)) ^ 2 * (2 - M / (2 * ρ)) / (1 - M / (2 * ρ)) ^ 2

theorem schwIndex_radial_hasDerivAt (M : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (hden : 1 - M / (2 * ρ) ≠ 0) :
    HasDerivAt (schwIndex M) (schwIndexRadialDeriv M ρ) ρ := by
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero (by norm_num) hρ
  have hdiv : HasDerivAt (fun r : ℝ => M / (2 * r)) (-M / (2 * ρ ^ 2)) ρ := by
    have h2r : HasDerivAt (fun r : ℝ => 2 * r) 2 ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (2 : ℝ)
    have h1 := (hasDerivAt_const ρ M).div h2r h2ρ
    refine h1.congr_deriv ?_
    field_simp [hρ]
    ring
  have hnum_in : HasDerivAt (fun r : ℝ => 1 + M / (2 * r)) (-M / (2 * ρ ^ 2)) ρ := by
    have h1 := (hasDerivAt_const ρ (1 : ℝ)).add hdiv
    refine h1.congr_deriv ?_; ring
  have hnum : HasDerivAt (fun r : ℝ => (1 + M / (2 * r)) ^ 3)
      (3 * (1 + M / (2 * ρ)) ^ 2 * (-M / (2 * ρ ^ 2))) ρ := by
    have h1 := hnum_in.pow 3
    refine h1.congr_deriv ?_
    norm_num
  have hden_d : HasDerivAt (fun r : ℝ => 1 - M / (2 * r)) (M / (2 * ρ ^ 2)) ρ := by
    have h1 := (hasDerivAt_const ρ (1 : ℝ)).sub hdiv
    refine h1.congr_deriv ?_; ring
  have hEq : schwIndex M = fun r => (1 + M / (2 * r)) ^ 3 / (1 - M / (2 * r)) :=
    funext (schwIndex_explicit M)
  rw [hEq]
  have hq := hnum.div hden_d hden
  refine hq.congr_deriv ?_
  unfold schwIndexRadialDeriv
  field_simp [hρ, hden]
  ring

/-- **Ścisłe przyciąganie promienia ku masie w dokładnej izotropowej metryce Schwarzschilda:**
dla `0 < M`, poza horyzontem `M < 2 r` i `L_opt < 0` krzywizna nieliniowego promienia Fermata
w dokładnym polu `schwIndex M` jest ściśle ujemna (bez przybliżenia Borna i bez parametru `γ`). -/
theorem fermat_ray_schwIndex_bends_toward_mass {M : ℝ} (hM : 0 < M) {x y vx vy : ℝ → ℝ}
    (hRay : IsFermatSphericalRay (schwIndex M) (schwIndexRadialDeriv M) x y vx vy)
    {s dn ax ay : ℝ}
    (hdn : HasDerivAt (fun t => schwIndex M (Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) dn s)
    (hax : HasDerivAt vx ax s) (hay : HasDerivAt vy ay s)
    (hOut : M < 2 * Real.sqrt ((x s) ^ 2 + (y s) ^ 2))
    (hLneg : opticalAngularMomentum (schwIndex M) x y vx vy s < 0) :
    vx s * ay - vy s * ax < 0 := by
  let r : ℝ := Real.sqrt ((x s) ^ 2 + (y s) ^ 2)
  obtain ⟨hrpos, _, _, _, _, _⟩ := hRay s
  have hcurv := fermat_ray_exact_curvature hRay hdn hax hay
  change vx s * ay - vy s * ax =
    -(schwIndexRadialDeriv M r / ((schwIndex M r) ^ 2 * r)) *
      opticalAngularMomentum (schwIndex M) x y vx vy s at hcurv
  have hx_lt1 : M / (2 * r) < 1 := (div_lt_one (by linarith)).mpr hOut
  have hx_pos : 0 < M / (2 * r) := div_pos hM (by linarith)
  have hp_pos : 0 < 1 + M / (2 * r) := by linarith
  have hm_pos : 0 < 1 - M / (2 * r) := by linarith
  have h2m_pos : 0 < 2 - M / (2 * r) := by linarith
  have hn_pos : 0 < schwIndex M r := by
    rw [schwIndex_explicit]; exact div_pos (pow_pos hp_pos 3) hm_pos
  have hneg_deriv : schwIndexRadialDeriv M r < 0 := by
    unfold schwIndexRadialDeriv
    have hnum_pos : 0 < (M / r ^ 2) * (1 + M / (2 * r)) ^ 2 * (2 - M / (2 * r)) := by positivity
    have hden_pos : 0 < (1 - M / (2 * r)) ^ 2 := sq_pos_of_pos hm_pos
    have hpos_frac : 0 < ((M / r ^ 2) * (1 + M / (2 * r)) ^ 2 * (2 - M / (2 * r))) / (1 - M / (2 * r)) ^ 2 :=
      div_pos hnum_pos hden_pos
    have hneg_eq :
        -(M / r ^ 2) * (1 + M / (2 * r)) ^ 2 * (2 - M / (2 * r)) / (1 - M / (2 * r)) ^ 2 =
        -(((M / r ^ 2) * (1 + M / (2 * r)) ^ 2 * (2 - M / (2 * r))) / (1 - M / (2 * r)) ^ 2) := by ring
    rw [hneg_eq]
    linarith
  have hfac_pos : 0 < -(schwIndexRadialDeriv M r / ((schwIndex M r) ^ 2 * r)) := by
    have hden_pos : 0 < (schwIndex M r) ^ 2 * r := mul_pos (sq_pos_of_pos hn_pos) hrpos
    have hneg_div : schwIndexRadialDeriv M r / ((schwIndex M r) ^ 2 * r) < 0 :=
      div_neg_of_neg_of_pos hneg_deriv hden_pos
    linarith
  rw [hcurv]
  exact mul_neg_of_pos_of_neg hfac_pos hLneg

/-! ### 3. Sektor EYMH (BFM) — monotoniczność masy, dylatacja czasu w rdzeniu i granica Bogomolnego/BPS -/

/-- Prawa strona równania Einsteina na funkcję masy `μ'(r)` w układzie Breitenlohnera–Forgácsa–Maisona (EYMH). -/
def bfmMassDeriv (αG lam r N w wp h hp : ℝ) : ℝ :=
  αG * (N * (wp ^ 2 + (1 / 2 : ℝ) * r ^ 2 * hp ^ 2) +
        (w ^ 2 - 1) ^ 2 / (2 * r ^ 2) + w ^ 2 * h ^ 2 +
        (lam / 4 : ℝ) * r ^ 2 * (h ^ 2 - 1) ^ 2)

/-- Prawa strona równania Einsteina na `(log A)'(r)` w układzie BFM (EYMH). -/
def bfmLogADeriv (αG r wp hp : ℝ) : ℝ :=
  αG * (2 * wp ^ 2 / r + r * hp ^ 2)

theorem bfmMassDeriv_nonneg {αG lam r N : ℝ}
    (hα : 0 ≤ αG) (hlam : 0 ≤ lam) (hN : 0 ≤ N) (w wp h hp : ℝ) :
    0 ≤ bfmMassDeriv αG lam r N w wp h hp := by
  unfold bfmMassDeriv
  have t1 : 0 ≤ N * (wp ^ 2 + (1 / 2 : ℝ) * r ^ 2 * hp ^ 2) := by positivity
  have t2 : 0 ≤ (w ^ 2 - 1) ^ 2 / (2 * r ^ 2) := by positivity
  have t3 : 0 ≤ w ^ 2 * h ^ 2 := by positivity
  have t4 : 0 ≤ (lam / 4 : ℝ) * r ^ 2 * (h ^ 2 - 1) ^ 2 := by positivity
  exact mul_nonneg hα (by linarith)

theorem bfmLogADeriv_nonneg {αG r : ℝ} (hα : 0 ≤ αG) (hr : 0 < r) (wp hp : ℝ) :
    0 ≤ bfmLogADeriv αG r wp hp := by
  unfold bfmLogADeriv
  have t1 : 0 ≤ 2 * wp ^ 2 / r := by positivity
  have t2 : 0 ≤ r * hp ^ 2 := by positivity
  exact mul_nonneg hα (by linarith)

/-- **Monotoniczność masy grawitującej monopola EYMH (`μ(r₁) ≤ μ(r₂)`):**
dla dowolnego rozwiązania równania `μ'(r) = bfmMassDeriv ...` na `[r₁, r₂]` z `αG ≥ 0, λ ≥ 0, N ≥ 0`
masa zamknięta w kuli rośnie monotonicznie z promieniem. -/
theorem bfmMass_monotone {αG lam r₁ r₂ : ℝ} (hα : 0 ≤ αG) (hlam : 0 ≤ lam) (hle : r₁ ≤ r₂)
    {μ N w wp h hp : ℝ → ℝ}
    (hN : ∀ r ∈ Set.Icc r₁ r₂, 0 ≤ N r)
    (hDeriv : ∀ r ∈ Set.Icc r₁ r₂,
      HasDerivAt μ (bfmMassDeriv αG lam r (N r) (w r) (wp r) (h r) (hp r)) r) :
    μ r₁ ≤ μ r₂ := by
  have hCont : ContinuousOn μ (Set.Icc r₁ r₂) :=
    fun r hr => (hDeriv r hr).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ μ (interior (Set.Icc r₁ r₂)) :=
    fun r hr => (hDeriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
  have hNonneg : ∀ r ∈ interior (Set.Icc r₁ r₂), 0 ≤ deriv μ r := fun r hr => by
    have hmem := interior_subset hr
    rw [(hDeriv r hmem).deriv]
    exact bfmMassDeriv_nonneg hα hlam (hN r hmem) (w r) (wp r) (h r) (hp r)
  exact monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂) hCont hDiff hNonneg
    (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle

/-- **Grawitacyjna dylatacja czasu w rdzeniu monopola EYMH (`A(r) ≤ 1` i `lapse(r) ≤ 1`):**
jeśli `(log A)' = bfmLogADeriv ≥ 0` na `[r₁, R]` z warunkiem asymptotycznym `log A(R) = 0` (`A(R) = 1`)
oraz `0 ≤ μ(r₁)` i `0 ≤ 1 - 2 μ(r₁) / r₁`, to w rdzeniu zachodzi `A(r₁) ≤ 1` oraz `A(r₁) √(1 - 2 μ(r₁)/r₁) ≤ 1`. -/
theorem bfm_core_redshift {αG r₁ R : ℝ} (hα : 0 ≤ αG) (hr₁ : 0 < r₁) (hle : r₁ ≤ R)
    {logA wp hp : ℝ → ℝ}
    (hDeriv : ∀ r ∈ Set.Icc r₁ R, HasDerivAt logA (bfmLogADeriv αG r (wp r) (hp r)) r)
    (hInf : logA R = 0)
    {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁) :
    Real.exp (logA r₁) ≤ 1 ∧
    Real.exp (logA r₁) * Real.sqrt (1 - 2 * μ₁ / r₁) ≤ 1 := by
  have hCont : ContinuousOn logA (Set.Icc r₁ R) :=
    fun r hr => (hDeriv r hr).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ logA (interior (Set.Icc r₁ R)) :=
    fun r hr => (hDeriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
  have hNonneg : ∀ r ∈ interior (Set.Icc r₁ R), 0 ≤ deriv logA r := fun r hr => by
    have hmem := interior_subset hr
    rw [(hDeriv r hmem).deriv]
    have hrpos : 0 < r := lt_of_lt_of_le hr₁ hmem.1
    exact bfmLogADeriv_nonneg hα hrpos (wp r) (hp r)
  have hlog_le : logA r₁ ≤ 0 := by
    rw [← hInf]
    exact monotoneOn_of_deriv_nonneg (convex_Icc r₁ R) hCont hDiff hNonneg
      (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  have hA_le : Real.exp (logA r₁) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hlog_le
  have hN_le : 1 - 2 * μ₁ / r₁ ≤ 1 := by
    have hdiv : 0 ≤ 2 * μ₁ / r₁ := by positivity
    linarith
  have hsq_le : Real.sqrt (1 - 2 * μ₁ / r₁) ≤ 1 := by
    have h1 := Real.sqrt_le_sqrt hN_le
    rwa [Real.sqrt_one] at h1
  refine ⟨hA_le, ?_⟩
  have hA_pos : 0 ≤ Real.exp (logA r₁) := (Real.exp_pos _).le
  have hsq_nn : 0 ≤ Real.sqrt (1 - 2 * μ₁ / r₁) := Real.sqrt_nonneg _
  nlinarith

/-- Płaska radialna gęstość energii monopola (`αG = 1, λ = 0, N = 1`). -/
def flatRadialEnergy (r w wp h hp : ℝ) : ℝ :=
  wp ^ 2 + (1 / 2 : ℝ) * r ^ 2 * hp ^ 2 + (w ^ 2 - 1) ^ 2 / (2 * r ^ 2) + w ^ 2 * h ^ 2

/-- **Dokładna radialna tożsamość Bogomolnego (dopełnienie do kwadratów):**
dla `r ≠ 0` energia radialna rozkłada się na sumę dwóch kwadratów równań BPS oraz pochodną całkowitą
`d/dr [h (1 - w²)] = h' (1 - w²) - 2 h w w'`. -/
theorem bogomolny_radial_identity {r : ℝ} (hr : r ≠ 0) (w wp h hp : ℝ) :
    flatRadialEnergy r w wp h hp =
      (wp + w * h) ^ 2 + (1 / 2 : ℝ) * (r * hp - (1 - w ^ 2) / r) ^ 2 +
        (hp * (1 - w ^ 2) - 2 * h * w * wp) := by
  unfold flatRadialEnergy
  field_simp [hr]
  ring

/-- **Radialna nierówność Bogomolnego z dokładnym warunkiem równości:**
energia radialna jest zawsze `≥ d/dr [h (1 - w²)]`, a równość zachodzi WTEDY I TYLKO WTEDY,
gdy spełnione są oba równania BPS 1. rzędu: `wp + w * h = 0` i `r * hp = (1 - w²) / r`. -/
theorem bogomolny_radial_ge_deriv {r : ℝ} (hr : r ≠ 0) (w wp h hp : ℝ) :
    hp * (1 - w ^ 2) - 2 * h * w * wp ≤ flatRadialEnergy r w wp h hp ∧
    (flatRadialEnergy r w wp h hp = hp * (1 - w ^ 2) - 2 * h * w * wp ↔
      wp + w * h = 0 ∧ r * hp = (1 - w ^ 2) / r) := by
  rw [bogomolny_radial_identity hr w wp h hp]
  refine ⟨by nlinarith [sq_nonneg (wp + w * h), sq_nonneg (r * hp - (1 - w ^ 2) / r)], ?_⟩
  constructor
  · intro heq
    have h1 : wp + w * h = 0 := by
      nlinarith [sq_nonneg (wp + w * h), sq_nonneg (r * hp - (1 - w ^ 2) / r)]
    have h2 : r * hp - (1 - w ^ 2) / r = 0 := by
      nlinarith [sq_nonneg (wp + w * h), sq_nonneg (r * hp - (1 - w ^ 2) / r)]
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- Analityczne rozwiązanie monopola BPS Prasada–Sommerfielda: `w(r) = r / sinh r`, `h(r) = cosh r / sinh r - 1 / r`. -/
def bpsW (r : ℝ) : ℝ := r / Real.sinh r
def bpsH (r : ℝ) : ℝ := Real.cosh r / Real.sinh r - 1 / r

/-- **Dokładna weryfikacja równań BPS 1. rzędu na rozwiązaniu Prasada–Sommerfielda (`r > 0`):**
`bpsW'(r) = -bpsW(r) · bpsH(r)` oraz `bpsH'(r) = (1 - bpsW(r)²) / r²`. -/
theorem bps_first_order_eqs {r : ℝ} (hr : 0 < r) :
    HasDerivAt bpsW (-(bpsW r * bpsH r)) r ∧
    HasDerivAt bpsH ((1 - (bpsW r) ^ 2) / r ^ 2) r := by
  have hsh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hcs : Real.sinh r * Real.sinh r - Real.cosh r * Real.cosh r = -1 := by
    linarith [Real.cosh_sq_sub_sinh_sq r]
  refine ⟨?_, ?_⟩
  · unfold bpsW bpsH
    have hd := (hasDerivAt_id r).div (Real.hasDerivAt_sinh r) hsh.ne'
    refine hd.congr_deriv ?_
    simp only [id_eq]
    field_simp [hr.ne', hsh.ne']
    ring
  · unfold bpsH bpsW
    have hd1 := (Real.hasDerivAt_cosh r).div (Real.hasDerivAt_sinh r) hsh.ne'
    have hd2 := (hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr.ne'
    have hd := hd1.sub hd2
    refine hd.congr_deriv ?_
    simp only [id_eq]
    rw [hcs]
    field_simp [hr.ne', hsh.ne']
    ring

/-- **Wysycenie granicy Bogomolnego przez monopol BPS Prasada–Sommerfielda:**
w każdym punkcie `r > 0` gęstość energii `flatRadialEnergy` rozwiązania BPS równa się dokładnie
pochodnej całkowitej `d/dr [bpsH r * (1 - bpsW r ^ 2)]`. -/
theorem bps_saturates_bogomolny {r : ℝ} (hr : 0 < r) :
    let wp : ℝ := -(bpsW r * bpsH r)
    let hp : ℝ := (1 - (bpsW r) ^ 2) / r ^ 2
    HasDerivAt (fun t : ℝ => bpsH t * (1 - (bpsW t) ^ 2)) (flatRadialEnergy r (bpsW r) wp (bpsH r) hp) r := by
  intro wp hp
  obtain ⟨hw, hh⟩ := bps_first_order_eqs hr
  have h1mw2 : HasDerivAt (fun t : ℝ => 1 - (bpsW t) ^ 2) (-2 * bpsW r * wp) r := by
    have hsq := hw.pow 2
    have hsub := (hasDerivAt_const r (1 : ℝ)).sub hsq
    refine hsub.congr_deriv ?_
    ring
  have hprod := hh.mul h1mw2
  have hsat : flatRadialEnergy r (bpsW r) wp (bpsH r) hp =
      hp * (1 - (bpsW r) ^ 2) - 2 * bpsH r * bpsW r * wp := by
    refine ((bogomolny_radial_ge_deriv hr.ne' (bpsW r) wp (bpsH r) hp).2).mpr ⟨?_, ?_⟩
    · dsimp only [wp]; ring
    · dsimp only [hp]; field_simp [hr.ne']
  refine hprod.congr_deriv ?_
  rw [hsat]
  ring

#print axioms plebanski_constitutive_exact
#print axioms inv_r_cart3_harmonic
#print axioms schw_radial_harmonic
#print axioms schwIndex_explicit
#print axioms schw_ppn_gamma_exact
#print axioms schw_ppn_gamma_tendsto
#print axioms schwIndex_second_order_exact
#print axioms log_schwIndex_even_part_neg
#print axioms schwIndex_radial_hasDerivAt
#print axioms fermat_ray_schwIndex_bends_toward_mass
#print axioms bfmMassDeriv_nonneg
#print axioms bfmLogADeriv_nonneg
#print axioms bfmMass_monotone
#print axioms bfm_core_redshift
#print axioms bogomolny_radial_identity
#print axioms bogomolny_radial_ge_deriv
#print axioms bps_first_order_eqs
#print axioms bps_saturates_bogomolny

end SeedCore.L5_UnifiedEYMHPlebanski
