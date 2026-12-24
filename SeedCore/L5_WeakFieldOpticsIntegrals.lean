import SeedCore.L5_SUNConfinementAndOpticalMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# SeedCore.L5_WeakFieldOpticsIntegrals — Ścisłe całki optyki geometrycznej w słabym polu (ugięcie światła `2(1+γ)GM/b` i opóźnienie Shapiro)

Fala 17, Moduł 2 — domyka punkt §5.4(b) z `58_RAPORT_FALA16_BARGMANN_SUN_OPTICAL.txt`
za pomocą rzeczywistych całek `intervalIntegral` i granic `Filter.Tendsto` (nie definicji):

1. **Związek z metryką optyczną z Fali 16 (`weakOpticalIndex`, `neg_deriv_weakOpticalIndex`):**
   - `weakOpticalIndex γ GM r := 1 + (1 + γ) * GM / r` — pierwszorzędowe rozwinięcie `opticalIndex γ (-GM / r)`
     uzasadnione przez `opticalIndex_hasDerivAt_zero` (pochodna `-(1 + γ)`).
   - `neg_deriv_weakOpticalIndex`: dla `0 < b` pochodna `-∂/∂b [weakOpticalIndex γ GM √(x² + b²)]`
     równa się dokładnie `deflectionIntegrand γ GM b x = (1 + γ) * GM * b / (√(x² + b²))³`.
2. **Całka kąta ugięcia światła w optyce geometrycznej (`deflectionIntegral`):**
   - `deflectionIntegral_exact`: dla `0 < b` i dowolnego `L : ℝ`,
     `∫ x in (-L)..L, deflectionIntegrand γ GM b x = (2 * (1 + γ) * GM / b) * (L / √(L² + b²))`.
   - `deflectionIntegral_tendsto`: przy `L → +∞` całka zbiega dokładnie do `2 * (1 + γ) * GM / b`.
   - `deflectionIntegral_gr_and_scalar`: `4 * GM / b` dla `γ = 1` (OTW) oraz `2 * GM / b` dla `γ = 0` (skalar BPS).
3. **Całka opóźnienia Shapiro wzdłuż promienia (`shapiroIntegral`):**
   - `shapiroIntegrand γ GM b x := weakOpticalIndex γ GM √(x² + b²) - 1 = (1 + γ) * GM / √(x² + b²)`.
   - `shapiroIntegral_exact`: dla `0 < b` i dowolnego `L : ℝ`,
     `∫ x in (-L)..L, shapiroIntegrand γ GM b x = 2 * (1 + γ) * GM * log ((L + √(L² + b²)) / b)`.
   - `shapiroIntegral_pos`: ściśle dodatnie opóźnienie dla `0 ≤ γ`, `0 < GM`, `0 < b`, `0 < L`.
   - `shapiroIntegral_asymptotic`: ścisła asymptotyka logarytmiczna
     `shapiroIntegral γ GM b L - 2 * (1 + γ) * GM * log (2 * L / b) → 0` przy `L → +∞`.

Uwaga metodologiczna: moduł wyprowadza całki ugięcia i opóźnienia z optyki geometrycznej dla zadanego
parametru `γ` (przybliżenie Borna wzdłuż prostego promienia w słabym polu `Φ = -GM/r`).
Dynamiczne wyprowadzenie `γ = 1` i potencjału `Φ` z kratowych równań SEED pozostaje otwartym zadaniem (§5.4c).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_WeakFieldOpticsIntegrals

open Real Filter MeasureTheory intervalIntegral
open SeedCore.L5_SUNConfinementAndOpticalMetric

/-! ### 1. Pierwszorzędowy współczynnik załamania i funkcja podcałkowa ugięcia -/

/-- Pierwszorzędowe rozwinięcie `opticalIndex γ (-GM / r)` (ze współczynnikiem `1 + γ` z `opticalIndex_hasDerivAt_zero`). -/
def weakOpticalIndex (γ GM r : ℝ) : ℝ :=
  1 + (1 + γ) * GM / r

/-- Funkcja podcałkowa kąta ugięcia w przybliżeniu Borna wzdłuż prostego promienia `r(x) = √(x² + b²)`:
`-∂/∂b [weakOpticalIndex γ GM √(x² + b²)] = (1 + γ) * GM * b / (√(x² + b²))³`. -/
def deflectionIntegrand (γ GM b x : ℝ) : ℝ :=
  (1 + γ) * GM * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3

/-- Funkcja podcałkowa opóźnienia Shapiro: `weakOpticalIndex γ GM √(x² + b²) - 1 = (1 + γ) * GM / √(x² + b²)`. -/
def shapiroIntegrand (γ GM b x : ℝ) : ℝ :=
  (1 + γ) * GM / Real.sqrt (x ^ 2 + b ^ 2)

/-- Całka kąta ugięcia na odcinku `[-L, L]`. -/
def deflectionIntegral (γ GM b L : ℝ) : ℝ :=
  ∫ x in (-L)..L, deflectionIntegrand γ GM b x

/-- Całka opóźnienia Shapiro na odcinku `[-L, L]`. -/
def shapiroIntegral (γ GM b L : ℝ) : ℝ :=
  ∫ x in (-L)..L, shapiroIntegrand γ GM b x

private lemma sqrt_sq_add_sq_pos {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 < Real.sqrt (x ^ 2 + b ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

/-- Związek funkcji podcałkowej z gradientem poprzecznym współczynnika załamania:
`-∂/∂b [weakOpticalIndex γ GM √(x² + b²)] = deflectionIntegrand γ GM b x`. -/
theorem neg_deriv_weakOpticalIndex (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun s => -weakOpticalIndex γ GM (Real.sqrt (x ^ 2 + s ^ 2)))
      (deflectionIntegrand γ GM b x) b := by
  have hinner : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * b) b := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * b ^ (2 - 1)) b := hasDerivAt_pow 2 b
    have h1 := hsq.const_add (x ^ 2)
    convert h1 using 1
    ring
  have hpos : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (x ^ 2 + s ^ 2))
      ((2 * b) / (2 * Real.sqrt (x ^ 2 + b ^ 2))) b :=
    hinner.sqrt hpos
  have hspos : Real.sqrt (x ^ 2 + b ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hb x).ne'
  have hinv : HasDerivAt (fun s : ℝ => ((1 + γ) * GM) / Real.sqrt (x ^ 2 + s ^ 2))
      ((0 * Real.sqrt (x ^ 2 + b ^ 2) - ((1 + γ) * GM) * ((2 * b) / (2 * Real.sqrt (x ^ 2 + b ^ 2)))) /
        (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2) b :=
    (hasDerivAt_const b ((1 + γ) * GM)).div hsqrt hspos
  have hadd := hinv.const_add (1 : ℝ)
  have hneg := hadd.neg
  refine hneg.congr_deriv ?_
  unfold deflectionIntegrand
  field_simp [hspos]
  ring

/-! ### 2. Ścisła całka kąta ugięcia światła i granica `L → +∞` -/

private lemma hasDerivAt_deflectionPrim (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((1 + γ) * GM / b) * (t / Real.sqrt (t ^ 2 + b ^ 2)))
      (deflectionIntegrand γ GM b x) x := by
  have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2) (2 * x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have h1 := hsq.add_const (b ^ 2)
    convert h1 using 1
    ring
  have hpos : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + b ^ 2))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 + b ^ 2))) x :=
    hinner.sqrt hpos
  have hspos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := sqrt_sq_add_sq_pos hb x
  have hdiv : HasDerivAt (fun t : ℝ => t / Real.sqrt (t ^ 2 + b ^ 2))
      ((1 * Real.sqrt (x ^ 2 + b ^ 2) - x * ((2 * x) / (2 * Real.sqrt (x ^ 2 + b ^ 2)))) /
        (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2) x :=
    (hasDerivAt_id x).div hsqrt hspos.ne'
  have hmul := hdiv.const_mul ((1 + γ) * GM / b)
  refine hmul.congr_deriv ?_
  have hsq_eq : (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  unfold deflectionIntegrand
  have hbne : b ≠ 0 := hb.ne'
  have hsne : Real.sqrt (x ^ 2 + b ^ 2) ≠ 0 := hspos.ne'
  field_simp [hbne, hsne]
  rw [hsq_eq]
  ring

/-- **Ścisła całka kąta ugięcia na odcinku `[-L, L]`:**
`deflectionIntegral γ GM b L = (2 * (1 + γ) * GM / b) * (L / √(L² + b²))`. -/
theorem deflectionIntegral_exact (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ) :
    deflectionIntegral γ GM b L =
      (2 * (1 + γ) * GM / b) * (L / Real.sqrt (L ^ 2 + b ^ 2)) := by
  have hcont : Continuous (deflectionIntegrand γ GM b) := by
    unfold deflectionIntegrand
    refine Continuous.div continuous_const ?_ fun x => pow_ne_zero 3 (sqrt_sq_add_sq_pos hb x).ne'
    exact ((continuous_pow 2).add continuous_const).sqrt.pow 3
  have hint : IntervalIntegrable (deflectionIntegrand γ GM b) volume (-L) L :=
    hcont.intervalIntegrable (-L) L
  unfold deflectionIntegral
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_deflectionPrim γ GM hb x) hint]
  have hneg_sq : (-L) ^ 2 = L ^ 2 := neg_sq L
  rw [hneg_sq]
  ring

private lemma tendsto_div_sqrt_sq_add (b : ℝ) :
    Tendsto (fun L : ℝ => L / Real.sqrt (L ^ 2 + b ^ 2)) atTop (nhds 1) := by
  have hinv_zero : Tendsto (fun L : ℝ => b ^ 2 / L ^ 2) atTop (nhds 0) := by
    have hpow : Tendsto (fun L : ℝ => L ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact tendsto_const_nhds.div_atTop hpow
  have hrad : Tendsto (fun L : ℝ => Real.sqrt (1 + b ^ 2 / L ^ 2)) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℝ => 1 + b ^ 2 / L ^ 2) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv_zero
    rw [add_zero] at h1
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    rwa [Real.sqrt_one] at h2
  have hrec : Tendsto (fun L : ℝ => (Real.sqrt (1 + b ^ 2 / L ^ 2))⁻¹) atTop (nhds 1) := by
    have h1 := hrad.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    rwa [inv_one] at h1
  refine hrec.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
  have hLne : L ≠ 0 := hL.ne'
  have hsq : L ^ 2 + b ^ 2 = L ^ 2 * (1 + b ^ 2 / L ^ 2) := by field_simp [hLne]
  rw [hsq, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  field_simp [hLne]

/-- **Granica kąta ugięcia światła przy `L → +∞`:**
`deflectionIntegral γ GM b L → 2 * (1 + γ) * GM / b`. -/
theorem deflectionIntegral_tendsto (γ GM : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (deflectionIntegral γ GM b) atTop (nhds (2 * (1 + γ) * GM / b)) := by
  have hEq : deflectionIntegral γ GM b =
      fun L => (2 * (1 + γ) * GM / b) * (L / Real.sqrt (L ^ 2 + b ^ 2)) :=
    funext (deflectionIntegral_exact γ GM hb)
  rw [hEq]
  have h1 := (tendsto_div_sqrt_sq_add b).const_mul (2 * (1 + γ) * GM / b)
  rwa [mul_one] at h1

/-- **Porównanie granic ugięcia światła: `4 GM / b` dla `γ = 1` (OTW) vs `2 GM / b` dla `γ = 0` (skalar BPS).** -/
theorem deflectionIntegral_gr_and_scalar (GM : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (deflectionIntegral 1 GM b) atTop (nhds (4 * GM / b)) ∧
    Tendsto (deflectionIntegral 0 GM b) atTop (nhds (2 * GM / b)) := by
  refine ⟨?_, ?_⟩
  · convert deflectionIntegral_tendsto 1 GM hb using 2
    ring
  · convert deflectionIntegral_tendsto 0 GM hb using 2
    ring

/-! ### 3. Ścisła całka opóźnienia Shapiro i jej asymptotyka logarytmiczna -/

private lemma add_sqrt_pos {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 < x + Real.sqrt (x ^ 2 + b ^ 2) := by
  have hlt : |x| < Real.sqrt (x ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by nlinarith)
  have hle := neg_abs_le x
  linarith

private lemma hasDerivAt_shapiroPrim (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ((1 + γ) * GM) * Real.log (t + Real.sqrt (t ^ 2 + b ^ 2)))
      (shapiroIntegrand γ GM b x) x := by
  have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2) (2 * x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have h1 := hsq.add_const (b ^ 2)
    convert h1 using 1
    ring
  have hpos : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + b ^ 2))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 + b ^ 2))) x :=
    hinner.sqrt hpos
  have hsum : HasDerivAt (fun t : ℝ => t + Real.sqrt (t ^ 2 + b ^ 2))
      (1 + (2 * x) / (2 * Real.sqrt (x ^ 2 + b ^ 2))) x :=
    (hasDerivAt_id x).add hsqrt
  have harg_ne : x + Real.sqrt (x ^ 2 + b ^ 2) ≠ 0 := (add_sqrt_pos hb x).ne'
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 + b ^ 2)))
      ((1 + (2 * x) / (2 * Real.sqrt (x ^ 2 + b ^ 2))) / (x + Real.sqrt (x ^ 2 + b ^ 2))) x :=
    hsum.log harg_ne
  have hmul := hlog.const_mul ((1 + γ) * GM)
  refine hmul.congr_deriv ?_
  have hsne : Real.sqrt (x ^ 2 + b ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hb x).ne'
  unfold shapiroIntegrand
  field_simp [hsne, harg_ne]
  ring

/-- **Ścisła całka opóźnienia Shapiro na odcinku `[-L, L]`:**
`shapiroIntegral γ GM b L = 2 * (1 + γ) * GM * log ((L + √(L² + b²)) / b)`. -/
theorem shapiroIntegral_exact (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ) :
    shapiroIntegral γ GM b L =
      2 * (1 + γ) * GM * Real.log ((L + Real.sqrt (L ^ 2 + b ^ 2)) / b) := by
  have hcont : Continuous (shapiroIntegrand γ GM b) := by
    unfold shapiroIntegrand
    exact Continuous.div continuous_const
      (((continuous_pow 2).add continuous_const).sqrt)
      (fun x => (sqrt_sq_add_sq_pos hb x).ne')
  have hint : IntervalIntegrable (shapiroIntegrand γ GM b) volume (-L) L :=
    hcont.intervalIntegrable (-L) L
  unfold shapiroIntegral
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_shapiroPrim γ GM hb x) hint]
  have hneg_sq : (-L) ^ 2 = L ^ 2 := neg_sq L
  rw [hneg_sq]
  have hp1 : 0 < L + Real.sqrt (L ^ 2 + b ^ 2) := add_sqrt_pos hb L
  have hp2 : 0 < -L + Real.sqrt (L ^ 2 + b ^ 2) := by
    simpa [hneg_sq] using add_sqrt_pos hb (-L)
  have hprod : (L + Real.sqrt (L ^ 2 + b ^ 2)) * (-L + Real.sqrt (L ^ 2 + b ^ 2)) = b ^ 2 := by
    have hsq : (Real.sqrt (L ^ 2 + b ^ 2)) ^ 2 = L ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hratio :
      (L + Real.sqrt (L ^ 2 + b ^ 2)) / (-L + Real.sqrt (L ^ 2 + b ^ 2)) =
      ((L + Real.sqrt (L ^ 2 + b ^ 2)) / b) ^ 2 := by
    field_simp [hp2.ne', hb.ne']
    nlinarith [hprod]
  have hlog_sub :
      Real.log (L + Real.sqrt (L ^ 2 + b ^ 2)) - Real.log (-L + Real.sqrt (L ^ 2 + b ^ 2)) =
      2 * Real.log ((L + Real.sqrt (L ^ 2 + b ^ 2)) / b) := by
    rw [← Real.log_div hp1.ne' hp2.ne', hratio, Real.log_pow]
    push_cast
    rfl
  calc ((1 + γ) * GM) * Real.log (L + Real.sqrt (L ^ 2 + b ^ 2)) -
        ((1 + γ) * GM) * Real.log (-L + Real.sqrt (L ^ 2 + b ^ 2))
      = ((1 + γ) * GM) * (Real.log (L + Real.sqrt (L ^ 2 + b ^ 2)) -
          Real.log (-L + Real.sqrt (L ^ 2 + b ^ 2))) := by ring
    _ = 2 * (1 + γ) * GM * Real.log ((L + Real.sqrt (L ^ 2 + b ^ 2)) / b) := by
        rw [hlog_sub]; ring

/-- Ścisła dodatniość całki opóźnienia Shapiro dla `0 ≤ γ`, `0 < GM`, `0 < b`, `0 < L`. -/
theorem shapiroIntegral_pos {γ GM b L : ℝ} (hγ : 0 ≤ γ) (hGM : 0 < GM) (hb : 0 < b) (hL : 0 < L) :
    0 < shapiroIntegral γ GM b L := by
  rw [shapiroIntegral_exact γ GM hb L]
  have hsq_gt : b < Real.sqrt (L ^ 2 + b ^ 2) := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith : b ^ 2 < L ^ 2 + b ^ 2)
    rwa [Real.sqrt_sq hb.le] at h
  have hgt1 : 1 < (L + Real.sqrt (L ^ 2 + b ^ 2)) / b := (one_lt_div hb).mpr (by linarith)
  have hlog : 0 < Real.log ((L + Real.sqrt (L ^ 2 + b ^ 2)) / b) := Real.log_pos hgt1
  positivity

/-- **Asymptotyka logarytmiczna opóźnienia Shapiro przy `L → +∞`:**
`shapiroIntegral γ GM b L - 2 * (1 + γ) * GM * log (2 * L / b) → 0`. -/
theorem shapiroIntegral_asymptotic (γ GM : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => shapiroIntegral γ GM b L - 2 * (1 + γ) * GM * Real.log (2 * L / b))
      atTop (nhds 0) := by
  have hinv_zero : Tendsto (fun L : ℝ => b ^ 2 / L ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hrad : Tendsto (fun L : ℝ => Real.sqrt (1 + b ^ 2 / L ^ 2)) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℝ => 1 + b ^ 2 / L ^ 2) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hinv_zero
    rw [add_zero] at h1
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    rwa [Real.sqrt_one] at h2
  have harg : Tendsto (fun L : ℝ => (1 + Real.sqrt (1 + b ^ 2 / L ^ 2)) / 2) atTop (nhds 1) := by
    have h1 : Tendsto (fun L : ℝ => (1 + Real.sqrt (1 + b ^ 2 / L ^ 2)) / 2) atTop
        (nhds ((1 + 1) / 2)) :=
      (tendsto_const_nhds.add hrad).div_const 2
    convert h1 using 2
    norm_num
  have hlog0 : Tendsto (fun L : ℝ => Real.log ((1 + Real.sqrt (1 + b ^ 2 / L ^ 2)) / 2))
      atTop (nhds 0) := by
    have h1 := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp harg
    rwa [Real.log_one] at h1
  have hscaled : Tendsto (fun L : ℝ =>
      2 * (1 + γ) * GM * Real.log ((1 + Real.sqrt (1 + b ^ 2 / L ^ 2)) / 2)) atTop (nhds 0) := by
    have h1 := hlog0.const_mul (2 * (1 + γ) * GM)
    rwa [mul_zero] at h1
  refine hscaled.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
  rw [shapiroIntegral_exact γ GM hb L]
  have hLne : L ≠ 0 := hL.ne'
  have hp1 : 0 < (L + Real.sqrt (L ^ 2 + b ^ 2)) / b := div_pos (add_sqrt_pos hb L) hb
  have hp2 : 0 < 2 * L / b := div_pos (by linarith) hb
  have hsq : L ^ 2 + b ^ 2 = L ^ 2 * (1 + b ^ 2 / L ^ 2) := by field_simp [hLne]
  have hdiv_eq : ((L + Real.sqrt (L ^ 2 + b ^ 2)) / b) / (2 * L / b) =
      (1 + Real.sqrt (1 + b ^ 2 / L ^ 2)) / 2 := by
    rw [hsq, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
    field_simp [hLne, hb.ne']
  have hsub : Real.log ((L + Real.sqrt (L ^ 2 + b ^ 2)) / b) - Real.log (2 * L / b) =
      Real.log ((1 + Real.sqrt (1 + b ^ 2 / L ^ 2)) / 2) := by
    rw [← Real.log_div hp1.ne' hp2.ne', hdiv_eq]
  rw [← hsub]
  ring

#print axioms neg_deriv_weakOpticalIndex
#print axioms deflectionIntegral_exact
#print axioms deflectionIntegral_tendsto
#print axioms deflectionIntegral_gr_and_scalar
#print axioms shapiroIntegral_exact
#print axioms shapiroIntegral_pos
#print axioms shapiroIntegral_asymptotic

end SeedCore.L5_WeakFieldOpticsIntegrals
