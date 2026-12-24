import SeedCore.L5_BPSIntegralAndRNAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analityczne usunięcie osobliwości profili BPS

Zmienną szeregu jest kwadrat promienia. Dzięki temu te same współczynniki
dadzą pole analityczne na całej przestrzeni euklidesowej, włącznie z zerem.
Funkcja `bpsW` z 31B ma w Lean wartość 0 w zerze przez dzielenie przez 0.
Jej regularne przedłużenie `regularW` zmienia wartość tylko w tym punkcie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSProfiles

open Filter Topology Real FormalMultilinearSeries
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-! ### Szeregi w zmiennej `t = r²` -/

/-- Szereg `Sₖ(t) = ∑ tⁿ / (2n+k)!`, zdefiniowany na całej prostej. -/
def series (k : ℕ) : ℝ → ℝ :=
  ofScalarsSum (fun n => ((Nat.factorial (2 * n + k) : ℝ))⁻¹)

/-- Porównanie z szeregiem wykładniczym daje nieskończony promień zbieżności. -/
theorem series_expansion (k : ℕ) :
    HasFPowerSeriesOnBall (series k)
      (ofScalars ℝ (fun n => ((Nat.factorial (2 * n + k) : ℝ))⁻¹)) 0 ⊤ := by
  let c : ℕ → ℝ := fun n => ((Nat.factorial (2 * n + k) : ℝ))⁻¹
  have hrad : (ofScalars ℝ c).radius = ⊤ := by
    refine radius_eq_top_of_summable_norm _ fun r => ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (r : ℝ))
    rw [ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg (by unfold c; positivity), smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold c
    apply inv_anti₀ (by positivity)
    exact_mod_cast Nat.factorial_le (show n ≤ 2 * n + k by omega)
  have h := (ofScalars ℝ c).hasFPowerSeriesOnBall (by rw [hrad]; exact WithTop.top_pos)
  rw [hrad] at h
  exact h

/-- Wszystkie szeregi pomocnicze są rzeczywiście analityczne. -/
theorem series_analytic (k : ℕ) (t : ℝ) : AnalyticAt ℝ (series k) t :=
  (series_expansion k).analyticAt_of_mem (by simp [Metric.eball_top])

/-- Postać skalarna szeregu. -/
theorem series_hasSum (k : ℕ) (t : ℝ) :
    HasSum (fun n => t ^ n / (Nat.factorial (2 * n + k) : ℝ)) (series k t) := by
  have h := (series_expansion k).hasSum (y := t) (by simp [Metric.eball_top])
  simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul, inv_mul_eq_div] using h

/-- Wydzielenie wyrazu stałego bez wprowadzania ilorazu w zerze. -/
theorem series_split (k : ℕ) (t : ℝ) :
    series k t = (Nat.factorial k : ℝ)⁻¹ + t * series (k + 2) t := by
  rw [← (series_hasSum k t).tsum_eq, (series_hasSum k t).summable.tsum_eq_zero_add,
    ← (series_hasSum (k + 2) t).tsum_eq, ← tsum_mul_left]
  simp only [pow_zero, mul_zero, zero_add, one_div]
  congr 1
  apply tsum_congr
  intro n
  rw [show 2 * (n + 1) + k = 2 * n + (k + 2) by omega, pow_succ]
  ring

/-- Wyraz stały szeregu. -/
theorem series_zero (k : ℕ) : series k 0 = (Nat.factorial k : ℝ)⁻¹ := by
  rw [series_split, zero_mul, add_zero]

/-- Związek szeregu parzystego z kosinusem hiperbolicznym. -/
theorem series_cosh (r : ℝ) : series 0 (r ^ 2) = Real.cosh r := by
  rw [← (series_hasSum 0 (r ^ 2)).tsum_eq, Real.cosh_eq_tsum]
  simp only [add_zero, pow_mul]

/-- Odzyskanie sinusa hiperbolicznego, także w punkcie zerowym. -/
theorem series_sinh (r : ℝ) : r * series 1 (r ^ 2) = Real.sinh r := by
  rw [← (series_hasSum 1 (r ^ 2)).tsum_eq, ← tsum_mul_left, Real.sinh_eq_tsum]
  apply tsum_congr
  intro n
  rw [pow_succ r (2 * n), pow_mul]
  ring

/-- Dodatniość szeregu dla argumentów nieujemnych. -/
theorem series_pos (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < series k t := by
  rw [← (series_hasSum k t).tsum_eq]
  exact (series_hasSum k t).summable.tsum_pos (fun n => by positivity) 0 (by
    simp only [pow_zero]
    positivity)

/-! ### Regularne współczynniki profili -/

/-- Współczynnik `H(r)/r` jako funkcja kwadratu promienia. -/
def higgsCoeff (t : ℝ) : ℝ := (series 2 t - series 3 t) / series 1 t

/-- Współczynnik `(1-W(r))/r²` jako funkcja kwadratu promienia. -/
def gaugeCoeff (t : ℝ) : ℝ := series 3 t / series 1 t

/-- Analityczne przedłużenie profilu cechowania. -/
def regularW (r : ℝ) : ℝ := (series 1 (r ^ 2))⁻¹

/-- Usunięta osobliwość współczynnika Higgsa. -/
theorem higgsCoeff_zero : higgsCoeff 0 = 1 / 3 := by
  norm_num [higgsCoeff, series_zero, Nat.factorial]

/-- Usunięta osobliwość współczynnika cechowania. -/
theorem gaugeCoeff_zero : gaugeCoeff 0 = 1 / 6 := by
  norm_num [gaugeCoeff, series_zero, Nat.factorial]

/-- Prawidłowa wartość profilu cechowania w środku monopola. -/
theorem regularW_zero : regularW 0 = 1 := by
  norm_num [regularW, series_zero, Nat.factorial]

/-- Surowy wzór z 31B ma inną wartość tylko w zerze. -/
theorem bpsW_zero : bpsW 0 = 0 := by simp [bpsW]

/-- Profil Higgsa z 31B ma już prawidłową wartość w zerze. -/
theorem bpsH_zero : bpsH 0 = 0 := by simp [bpsH]

/-- Zgodność z profilem 31B w każdym punkcie niezerowym. -/
theorem regularW_eq {r : ℝ} (hr : r ≠ 0) : regularW r = bpsW r := by
  unfold regularW bpsW
  rw [← series_sinh]
  field_simp [hr, (series_pos 1 (sq_nonneg r)).ne']

/-- Dokładna faktoryzacja różnicy od wartości w środku monopola. -/
theorem regularW_factor (r : ℝ) : 1 - regularW r = r ^ 2 * gaugeCoeff (r ^ 2) := by
  have h : series 1 (r ^ 2) = 1 + r ^ 2 * series 3 (r ^ 2) := by
    simpa only [Nat.factorial_one, Nat.cast_one, inv_one] using series_split 1 (r ^ 2)
  unfold regularW gaugeCoeff
  field_simp [(series_pos 1 (sq_nonneg r)).ne']
  linarith

/-- Dokładna faktoryzacja profilu Higgsa na całej prostej. -/
theorem bpsH_factor (r : ℝ) : bpsH r = r * higgsCoeff (r ^ 2) := by
  by_cases hr : r = 0
  · rw [hr, bpsH_zero, zero_mul]
  have h : series 0 (r ^ 2) - series 1 (r ^ 2) =
      r ^ 2 * (series 2 (r ^ 2) - series 3 (r ^ 2)) := by
    rw [series_split 0, series_split 1]
    norm_num [Nat.factorial]
    ring
  unfold bpsH higgsCoeff
  rw [← series_sinh, ← series_cosh]
  field_simp [hr, (series_pos 1 (sq_nonneg r)).ne']
  linarith

/-- Analityczność współczynnika Higgsa również dla argumentu zerowego. -/
theorem higgsCoeff_analytic {t : ℝ} (ht : 0 ≤ t) : AnalyticAt ℝ higgsCoeff t :=
  ((series_analytic 2 t).sub (series_analytic 3 t)).div (series_analytic 1 t)
    (series_pos 1 ht).ne'

/-- Analityczność współczynnika cechowania również dla argumentu zerowego. -/
theorem gaugeCoeff_analytic {t : ℝ} (ht : 0 ≤ t) : AnalyticAt ℝ gaugeCoeff t :=
  (series_analytic 3 t).div (series_analytic 1 t) (series_pos 1 ht).ne'

/-- Rzeczywista analityczność przedłużonego profilu cechowania. -/
theorem regularW_analytic (r : ℝ) : AnalyticAt ℝ regularW r := by
  have hs : AnalyticAt ℝ (fun x : ℝ => x ^ 2) r := analyticAt_id.pow 2
  exact ((series_analytic 1 (r ^ 2)).fun_comp (f := fun x : ℝ => x ^ 2) hs).inv (series_pos 1 (sq_nonneg r)).ne'

/-- Rzeczywista analityczność całego profilu Higgsa z 31B. -/
theorem bpsH_analytic (r : ℝ) : AnalyticAt ℝ bpsH r := by
  rw [show bpsH = fun s => s * higgsCoeff (s ^ 2) from funext bpsH_factor]
  have hs : AnalyticAt ℝ (fun x : ℝ => x ^ 2) r := analyticAt_id.pow 2
  exact analyticAt_id.mul ((higgsCoeff_analytic (sq_nonneg r)).fun_comp (f := fun x : ℝ => x ^ 2) hs)

/-- Ciągłość przedłużonego profilu cechowania na całej prostej. -/
theorem regularW_continuous : Continuous regularW :=
  continuous_iff_continuousAt.mpr fun r => (regularW_analytic r).continuousAt

/-- Ciągłość oryginalnego profilu Higgsa na całej prostej. -/
theorem bpsH_continuous : Continuous bpsH :=
  continuous_iff_continuousAt.mpr fun r => (bpsH_analytic r).continuousAt

/-! ### Granice i pochodne w początku -/

/-- Kwadrat promienia dąży do zera również w filtrze przekłutym. -/
private theorem sq_tendsto_zero : Tendsto (fun r : ℝ => r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using ht.pow 2

/-- Pierwsza granica współczynnika Higgsa, w mocniejszej wersji obustronnej. -/
theorem bpsH_div_tendsto :
    Tendsto (fun r : ℝ => bpsH r / r) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  rw [← higgsCoeff_zero]
  refine ((higgsCoeff_analytic le_rfl).continuousAt.tendsto.comp sq_tendsto_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : r ≠ 0 := hr
  rw [bpsH_factor, Function.comp_apply, mul_div_cancel_left₀ _ h]

/-- Druga granica, dla oryginalnego wzoru `bpsW` poza zerem. -/
theorem bpsW_deficit_tendsto :
    Tendsto (fun r : ℝ => (1 - bpsW r) / r ^ 2) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  rw [← gaugeCoeff_zero]
  refine ((gaugeCoeff_analytic le_rfl).continuousAt.tendsto.comp sq_tendsto_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : r ≠ 0 := hr
  rw [← regularW_eq h, regularW_factor, Function.comp_apply, mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]

/-- Obie żądane granice prawostronne. -/
theorem origin_limits :
    Tendsto (fun r : ℝ => bpsH r / r) (𝓝[>] 0) (𝓝 (1 / 3)) ∧
    Tendsto (fun r : ℝ => (1 - bpsW r) / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) :=
  ⟨bpsH_div_tendsto.mono_left (nhdsGT_le_nhdsNE _), bpsW_deficit_tendsto.mono_left (nhdsGT_le_nhdsNE _)⟩

/-- Granica profilu cechowania wzdłuż niezerowych argumentów. -/
theorem bpsW_tendsto_one_zero : Tendsto bpsW (𝓝[≠] 0) (𝓝 1) := by
  rw [← regularW_zero]
  refine (regularW_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact regularW_eq hr

/-- Pochodna profilu Higgsa w początku wynosi dokładnie `1/3`. -/
theorem bpsH_deriv_zero : HasDerivAt bpsH (1 / 3) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  exact bpsH_div_tendsto.congr fun r => by rw [slope_def_field, bpsH_zero, sub_zero, sub_zero]

/-- Pochodna regularnego profilu cechowania w początku znika. -/
theorem regularW_deriv_zero : HasDerivAt regularW 0 0 := by
  have ht : Tendsto (fun r : ℝ => -r * gaugeCoeff (r ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => -r * gaugeCoeff (r ^ 2)) 0 :=
      continuousAt_id.neg.mul
        ((gaugeCoeff_analytic (sq_nonneg 0)).continuousAt.comp (f := fun x : ℝ => x ^ 2) (continuousAt_id.pow 2))
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  rw [hasDerivAt_iff_tendsto_slope]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : r ≠ 0 := hr
  rw [slope_def_field, regularW_zero, sub_zero, ← neg_sub, regularW_factor]
  field_simp [h]

/-! ### Globalne oszacowania współczynników z dodatnich szeregów -/

/-- Porównanie odpowiadających sobie wyrazów trzech szeregów. -/
private theorem term_bounds {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    let a := t ^ n / (Nat.factorial (2 * n + 1) : ℝ)
    let b := t ^ n / (Nat.factorial (2 * n + 2) : ℝ)
    let c := t ^ n / (Nat.factorial (2 * n + 3) : ℝ)
    6 * c ≤ a ∧ 2 * c ≤ b - c ∧ 3 * (b - c) ≤ a := by
  intro a b c
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : b = (2 * (n : ℝ) + 3) * c := by
    unfold b c
    rw [Nat.factorial_succ (2 * n + 2), Nat.cast_mul]
    push_cast
    field_simp
    ring
  have ha : a = (2 * (n : ℝ) + 2) * b := by
    unfold a b
    rw [Nat.factorial_succ (2 * n + 1), Nat.cast_mul]
    push_cast
    field_simp
    ring
  rw [ha, hb]
  have h₁ : 0 ≤ (n : ℝ) * c := by positivity
  have h₂ : 0 ≤ (n : ℝ) ^ 2 * c := by positivity
  constructor
  · linarith
  constructor <;> linarith

/-- Oszacowanie obu współczynników na całej półosi. Stałe są osiągane w zerze. -/
theorem coeff_bounds {t : ℝ} (ht : 0 ≤ t) :
    (0 < higgsCoeff t ∧ higgsCoeff t ≤ 1 / 3) ∧
    (0 < gaugeCoeff t ∧ gaugeCoeff t ≤ 1 / 6) := by
  have ha := series_hasSum 1 t
  have hb := series_hasSum 2 t
  have hc := series_hasSum 3 t
  have h₁ : 6 * series 3 t ≤ series 1 t :=
    hasSum_le (fun n => (term_bounds ht n).1) (hc.mul_left 6) ha
  have h₂ : 2 * series 3 t ≤ series 2 t - series 3 t :=
    hasSum_le (fun n => (term_bounds ht n).2.1) (hc.mul_left 2) (hb.sub hc)
  have h₃ : 3 * (series 2 t - series 3 t) ≤ series 1 t :=
    hasSum_le (fun n => (term_bounds ht n).2.2) ((hb.sub hc).mul_left 3) ha
  have hp := series_pos 1 ht
  have hq := series_pos 3 ht
  unfold higgsCoeff gaugeCoeff
  refine ⟨⟨div_pos (by linarith) hp, ?_⟩, ⟨div_pos hq hp, ?_⟩⟩ <;>
    rw [div_le_iff₀ hp] <;> linarith

/-- Ścisłe oszacowania dla dodatnich promieni. -/
theorem profiles_bounds {r : ℝ} (hr : 0 < r) :
    (0 < bpsH r ∧ bpsH r ≤ r / 3) ∧ (0 < bpsW r ∧ bpsW r < 1) := by
  obtain ⟨⟨hf, hf'⟩, hg⟩ := coeff_bounds (sq_nonneg r)
  rw [bpsH_factor]
  refine ⟨⟨mul_pos hr hf, ?_⟩, ⟨(bpsW_bounds hr).1, ?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left hf' hr.le]
  · rw [← regularW_eq hr.ne', ← sub_pos, regularW_factor]
    exact mul_pos (sq_pos_of_pos hr) hg.1

end SeedCore.L5_BPSProfiles
end

/-!
## Rdzeń analityczny i energia monopola

`radialEnergy` jest dokładnie integrandem 31B. Po zdjęciu jakobianu `r²`
otrzymujemy `volumeDensity` z maksimum `1/3` w zerze. W tych jednostkach
całkujemy objętościowo z miarą `d³x / (4π)`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSProfiles

open Filter Topology MeasureTheory
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-! ### Regularne równania pierwszego rzędu -/

/-- Zregularizowana postać ilorazu `(1-W²)/r²`. -/
def higgsSlope (r : ℝ) : ℝ := gaugeCoeff (r ^ 2) * (1 + regularW r)

/-- Zwykła postać pochodnej w punktach niezerowych. -/
theorem higgsSlope_eq {r : ℝ} (hr : r ≠ 0) :
    higgsSlope r = (1 - bpsW r ^ 2) / r ^ 2 := by
  unfold higgsSlope
  rw [← regularW_eq hr, eq_div_iff (pow_ne_zero 2 hr)]
  linear_combination -(1 + regularW r) * regularW_factor r

/-- Równania BPS przedłużone do środka monopola bez dzielenia przez zero. -/
theorem regular_first_order {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt regularW (-(regularW r * bpsH r)) r ∧ HasDerivAt bpsH (higgsSlope r) r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    rw [bpsH_zero, mul_zero, neg_zero]
    refine ⟨regularW_deriv_zero, ?_⟩
    convert bpsH_deriv_zero using 1
    norm_num [higgsSlope, regularW_zero, gaugeCoeff_zero]
  · rw [regularW_eq hp.ne', higgsSlope_eq hp.ne']
    obtain ⟨hw, hh⟩ := bps_first_order_eqs hp
    refine ⟨hw.congr_of_eventuallyEq ?_, hh⟩
    filter_upwards [lt_mem_nhds hp] with x hx
    exact regularW_eq hx.ne'

/-- Regularny profil cechowania jest dodatni i nie przekracza jedynki. -/
theorem regularW_bounds (r : ℝ) : 0 < regularW r ∧ regularW r ≤ 1 := by
  refine ⟨inv_pos.mpr (series_pos 1 (sq_nonneg r)), ?_⟩
  rw [← sub_nonneg, regularW_factor]
  exact mul_nonneg (sq_nonneg _) (coeff_bounds (sq_nonneg r)).2.1.le

/-- Oba składniki określające gęstość objętościową mają wspólną ostrą granicę. -/
theorem slope_bounds (r : ℝ) :
    (0 < higgsSlope r ∧ higgsSlope r ≤ 1 / 3) ∧
    (0 < regularW r * higgsCoeff (r ^ 2) ∧ regularW r * higgsCoeff (r ^ 2) ≤ 1 / 3) := by
  obtain ⟨⟨hf, hf'⟩, hg, hg'⟩ := coeff_bounds (sq_nonneg r)
  obtain ⟨hw, hw'⟩ := regularW_bounds r
  unfold higgsSlope
  refine ⟨⟨mul_pos hg (by positivity), ?_⟩, mul_pos hw hf, ?_⟩
  · nlinarith
  · nlinarith

/-- Ścisły wzrost profilu Higgsa na półosi. -/
theorem bpsH_strictMono : StrictMonoOn bpsH (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) bpsH_continuous.continuousOn ?_
  intro r hr
  rw [(regular_first_order (Set.mem_Ici.mp (interior_subset hr))).2.deriv]
  exact (slope_bounds r).1.1

/-- Ścisły spadek profilu cechowania na półosi. -/
theorem regularW_strictAnti : StrictAntiOn regularW (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) regularW_continuous.continuousOn ?_
  intro r hr
  rw [interior_Ici, Set.mem_Ioi] at hr
  rw [(regular_first_order hr.le).1.deriv]
  exact neg_neg_of_pos (mul_pos (regularW_bounds r).1 (profiles_bounds hr).1.1)

/-! ### Obie gęstości energii -/

/-- Radialna gęstość energii, z dokładnie tymi argumentami co w całce 31B. -/
def radialEnergy (r : ℝ) : ℝ :=
  flatRadialEnergy r (bpsW r) (-(bpsW r * bpsH r)) (bpsH r) ((1 - bpsW r ^ 2) / r ^ 2)

/-- Gęstość po zdjęciu jakobianu, zdefiniowana również w środku monopola. -/
def volumeDensity (r : ℝ) : ℝ :=
  higgsSlope r ^ 2 + 2 * (regularW r * higgsCoeff (r ^ 2)) ^ 2

/-- Wartość gęstości objętościowej w rdzeniu. -/
theorem volumeDensity_zero : volumeDensity 0 = 1 / 3 := by
  norm_num [volumeDensity, higgsSlope, regularW_zero, higgsCoeff_zero, gaugeCoeff_zero]

/-- Globalne ograniczenie gęstości z ostrą stałą. -/
theorem volumeDensity_bounds (r : ℝ) : 0 < volumeDensity r ∧ volumeDensity r ≤ 1 / 3 := by
  obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := slope_bounds r
  unfold volumeDensity
  exact ⟨by positivity, by nlinarith⟩

/-- Wartość maksymalna jest osiągana wyłącznie w początku. -/
theorem volumeDensity_lt_center {r : ℝ} (hr : r ≠ 0) : volumeDensity r < volumeDensity 0 := by
  have hw : regularW r < 1 := by
    rw [← sub_pos, regularW_factor]
    exact mul_pos (sq_pos_of_ne_zero hr) (coeff_bounds (sq_nonneg r)).2.1
  obtain ⟨⟨ha, ha'⟩, hb, _⟩ := slope_bounds r
  have hf := (coeff_bounds (sq_nonneg r)).1
  have hlt : regularW r * higgsCoeff (r ^ 2) < 1 / 3 := by nlinarith [hf.1, hf.2]
  rw [volumeDensity_zero]
  unfold volumeDensity
  nlinarith

/-- W zerze surowa gęstość radialna z 31B znika. -/
theorem radialEnergy_zero : radialEnergy 0 = 0 := by
  simp [radialEnergy, flatRadialEnergy, bpsH_zero, bpsW_zero]

/-- Wynik nie zależy od konwencji dzielenia w środku. Można wstawić prawdziwe pochodne. -/
theorem radialEnergy_deriv {r : ℝ} (hr : 0 ≤ r) :
    radialEnergy r = flatRadialEnergy r (regularW r) (deriv regularW r)
      (bpsH r) (deriv bpsH r) := by
  rw [(regular_first_order hr).1.deriv, (regular_first_order hr).2.deriv]
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [radialEnergy_zero, flatRadialEnergy, bpsH_zero, regularW_zero]
  · rw [regularW_eq hp.ne', higgsSlope_eq hp.ne']
    rfl

/-- Dokładne zdjęcie jakobianu sferycznego `r²` z gęstości 31B. -/
theorem radialEnergy_factor (r : ℝ) : radialEnergy r = r ^ 2 * volumeDensity r := by
  by_cases hr : r = 0
  · simp [hr, radialEnergy_zero]
  unfold volumeDensity radialEnergy flatRadialEnergy
  rw [higgsSlope_eq hr, regularW_eq hr, bpsH_factor]
  field_simp [hr]
  ring

/-- Wszędzie zachodzi `0 ≤ e(r) ≤ r²/3`. -/
theorem radialEnergy_bounds (r : ℝ) : 0 ≤ radialEnergy r ∧ radialEnergy r ≤ r ^ 2 / 3 := by
  rw [radialEnergy_factor]
  have h := volumeDensity_bounds r
  exact ⟨mul_nonneg (sq_nonneg _) h.1.le, by linarith [mul_le_mul_of_nonneg_left h.2 (sq_nonneg r)]⟩

/-- Dodatniość integrandu poza środkiem. -/
theorem radialEnergy_pos {r : ℝ} (hr : r ≠ 0) : 0 < radialEnergy r := by
  rw [radialEnergy_factor]
  exact mul_pos (sq_pos_of_ne_zero hr) (volumeDensity_bounds r).1

/-- Gęstość objętościowa jest rzeczywiście analityczna także w początku. -/
theorem volumeDensity_analytic (r : ℝ) : AnalyticAt ℝ volumeDensity r := by
  have hs : AnalyticAt ℝ (fun x : ℝ => x ^ 2) r := analyticAt_id.pow 2
  have hf := (higgsCoeff_analytic (sq_nonneg r)).fun_comp (f := fun x : ℝ => x ^ 2) hs
  have hg := (gaugeCoeff_analytic (sq_nonneg r)).fun_comp (f := fun x : ℝ => x ^ 2) hs
  have hw := regularW_analytic r
  have hd : AnalyticAt ℝ higgsSlope r := hg.mul (analyticAt_const.add hw)
  exact (hd.pow 2).add (analyticAt_const.mul ((hw.mul hf).pow 2))

/-- Analityczność integrandu 31B, mimo pozornego dzielenia przez zero. -/
theorem radialEnergy_analytic (r : ℝ) : AnalyticAt ℝ radialEnergy r := by
  rw [show radialEnergy = fun x => x ^ 2 * volumeDensity x from funext radialEnergy_factor]
  exact (analyticAt_id.pow 2).mul (volumeDensity_analytic r)

/-- Dokładna granica ilorazu gęstości radialnej przez jakobian. -/
theorem volumeDensity_limit :
    Tendsto (fun r : ℝ => radialEnergy r / r ^ 2) (𝓝[≠] 0) (𝓝 (1 / 3)) := by
  rw [← volumeDensity_zero]
  refine ((volumeDensity_analytic 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : r ≠ 0 := hr
  rw [radialEnergy_factor, mul_div_cancel_left₀ _ (pow_ne_zero 2 h)]

/-- Wersja prawostronna obu granic gęstości. -/
theorem density_limits :
    Tendsto radialEnergy (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ => radialEnergy r / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  refine ⟨?_, volumeDensity_limit.mono_left (nhdsGT_le_nhdsNE _)⟩
  simpa only [radialEnergy_zero] using
    (radialEnergy_analytic 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-! ### Tożsamość brzegowa z regularnym początkiem i całka niewłaściwa -/

/-- Człon brzegowy nie zmienia się po przedłużeniu profilu `W`. -/
theorem boundary_regular :
    bpsBoundary = fun r => bpsH r * (1 - regularW r ^ 2) := by
  ext r
  by_cases hr : r = 0
  · simp [hr, bpsBoundary, bpsH_zero]
  · rw [bpsBoundary, regularW_eq hr]

/-- Analityczność członu brzegowego na całej prostej. -/
theorem boundary_analytic (r : ℝ) : AnalyticAt ℝ bpsBoundary r := by
  rw [boundary_regular]
  exact (bpsH_analytic r).mul (analyticAt_const.sub ((regularW_analytic r).pow 2))

/-- Zerowy wkład brzegu w środku monopola. -/
theorem boundary_zero : bpsBoundary 0 = 0 := by simp [bpsBoundary, bpsH_zero]

/-- Wysycenie Bogomolnego z uwzględnieniem końca `r = 0`. -/
theorem boundary_deriv {r : ℝ} (hr : 0 ≤ r) : HasDerivAt bpsBoundary (radialEnergy r) r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    rw [boundary_regular, radialEnergy_zero]
    have hd := bpsH_deriv_zero.mul
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (regularW_deriv_zero.pow 2))
    exact hd.congr_deriv (by simp [regularW_zero, bpsH_zero])
  · exact bps_saturates_bogomolny hp

/-- Energia wewnątrz kuli jest ściśle rosnącą funkcją promienia. -/
theorem boundary_strictMono : StrictMonoOn bpsBoundary (Set.Ici 0) := by
  have hc : Continuous bpsBoundary :=
    continuous_iff_continuousAt.mpr fun r => (boundary_analytic r).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn ?_
  intro r hr
  rw [interior_Ici, Set.mem_Ioi] at hr
  rw [(boundary_deriv hr.le).deriv]
  exact radialEnergy_pos hr.ne'

/-- Wersja całki 31B obejmująca również dolny koniec `a = 0`. -/
theorem interval_energy_exact {a R : ℝ} (ha : 0 ≤ a) (hle : a ≤ R) :
    (∫ r in a..R, radialEnergy r) = bpsBoundary R - bpsBoundary a := by
  rcases ha.eq_or_lt with he | hp
  · subst a
    have hc : Continuous bpsBoundary :=
      continuous_iff_continuousAt.mpr fun r => (boundary_analytic r).continuousAt
    have hd : Continuous radialEnergy :=
      continuous_iff_continuousAt.mpr fun r => (radialEnergy_analytic r).continuousAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hc.continuousOn
      (fun r hr => boundary_deriv hr.1.le) (hd.intervalIntegrable _ _)
  · exact bps_interval_energy_exact hp hle

/-- Całka rzeczywistej gęstości od zera do `R`. -/
theorem core_energy {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, radialEnergy r) = bpsBoundary R := by
  rw [interval_energy_exact le_rfl hR, boundary_zero, sub_zero]

/-- Całkowalność na półosi wynika z dodatniości pochodnej i granicy 31B. -/
theorem radialEnergy_integrable : IntegrableOn radialEnergy (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hr => boundary_deriv hr)
    (fun r _ => (radialEnergy_bounds r).1) bpsBoundary_tendsto_one_atTop

/-- Rzeczywista całka na półosi zewnętrznej, dokładna dla każdego `R ≥ 0`. -/
theorem exterior_energy {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in Set.Ioi R, radialEnergy r) = 1 - bpsBoundary R :=
  integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ hr => boundary_deriv (hR.trans hr))
    (fun r _ => (radialEnergy_bounds r).1) bpsBoundary_tendsto_one_atTop

/-- Energia na całej półosi jako pojedyncza całka Lebesgue’a. -/
theorem total_energy : (∫ r in Set.Ioi (0 : ℝ), radialEnergy r) = 1 := by
  rw [exterior_energy le_rfl, boundary_zero, sub_zero]

/-- Ścisłe rozdzielenie masy między kulę i jej dopełnienie. -/
theorem core_plus_exterior {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, radialEnergy r) + (∫ r in Set.Ioi R, radialEnergy r) = 1 := by
  rw [core_energy hR, exterior_energy hR]
  ring

/-- Dokładny czynnik sześcienny w energii małych kul. -/
theorem boundary_factor (r : ℝ) :
    bpsBoundary r = r ^ 3 * (higgsCoeff (r ^ 2) * higgsSlope r) := by
  rw [boundary_regular]
  dsimp only
  rw [bpsH_factor]
  unfold higgsSlope
  linear_combination r * higgsCoeff (r ^ 2) * (1 + regularW r) * regularW_factor r

/-- Ostra globalna granica sześcienna dla energii kuli. -/
theorem core_energy_cubic {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in (0 : ℝ)..R, radialEnergy r) ≤ R ^ 3 / 9 := by
  rw [core_energy hR, boundary_factor]
  have h := (coeff_bounds (sq_nonneg R)).1
  have d := (slope_bounds R).1
  have hprod := mul_le_mul h.2 d.2 d.1.le (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hprod (pow_nonneg hR 3)]

/-- Stała `1/9` jest asymptotycznie dokładna dla rzeczywistej energii kuli. -/
theorem core_energy_cubic_limit :
    Tendsto (fun R : ℝ => (∫ r in (0 : ℝ)..R, radialEnergy r) / R ^ 3)
      (𝓝[>] 0) (𝓝 (1 / 9)) := by
  have hs : ContinuousAt (fun r : ℝ => r ^ 2) 0 := continuousAt_id.pow 2
  have hf := (higgsCoeff_analytic (sq_nonneg 0)).continuousAt.comp (f := fun x : ℝ => x ^ 2) hs
  have hg := (gaugeCoeff_analytic (sq_nonneg 0)).continuousAt.comp (f := fun x : ℝ => x ^ 2) hs
  have hd : ContinuousAt higgsSlope 0 :=
    hg.mul (continuousAt_const.add regularW_continuous.continuousAt)
  have ht : Tendsto (fun r : ℝ => higgsCoeff (r ^ 2) * higgsSlope r)
      (𝓝[>] 0) (𝓝 (1 / 9)) := by
    have hp : (higgsCoeff ∘ fun x : ℝ => x ^ 2) 0 * higgsSlope 0 = 1 / 9 := by
      norm_num [Function.comp_apply, higgsCoeff_zero, higgsSlope, gaugeCoeff_zero, regularW_zero]
    rw [← hp]
    exact (hf.mul hd).tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  rw [core_energy hp.le, boundary_factor, mul_div_cancel_left₀ _ (pow_ne_zero 3 hp.ne')]

/-- W jednostkach całkowitej energii równej jeden dzielimy gęstość objętościową
przez pole sfery jednostkowej. Wartość w środku wynika z przedłużenia analitycznego. -/
theorem normalized_density_zero : volumeDensity 0 / (4 * Real.pi) = 1 / (12 * Real.pi) := by
  rw [volumeDensity_zero]
  ring

end SeedCore.L5_BPSProfiles
end

/-!
## Równania radialne w zmiennej kwadratu promienia

Oznaczmy `t = r²`, `F(t) = H(r)/r`, `G(t) = (1-W(r))/r²`. Równania w tej
zmiennej posłużą do porównania krzywizny z gradientem kowariantnym w ℝ³.
Żadna z końcowych tożsamości nie wymaga wyłączania środka.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSProfiles

open Filter Topology FormalMultilinearSeries
open SeedCore.L5_UnifiedEYMHPlebanski

/-- Pierwsza pochodna szeregu w zerze, odczytana z drugiego współczynnika. -/
theorem series_deriv_zero (k : ℕ) :
    HasDerivAt (series k) (Nat.factorial (2 + k) : ℝ)⁻¹ 0 := by
  have hd := (series_expansion k).hasFPowerSeriesAt.hasDerivAt
  simpa only [ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] using hd

/-- Współczynnik sześcienny w rozwinięciu profilu Higgsa. -/
theorem higgsCoeff_deriv_zero : HasDerivAt higgsCoeff (-(1 / 45)) 0 := by
  have hd := ((series_deriv_zero 2).sub (series_deriv_zero 3)).div (series_deriv_zero 1)
    (series_pos 1 le_rfl).ne'
  exact hd.congr_deriv (by norm_num [series_zero, Nat.factorial])

/-- Współczynnik czwartego rzędu w rozwinięciu deficytu profilu cechowania. -/
theorem gaugeCoeff_deriv_zero : HasDerivAt gaugeCoeff (-(7 / 360)) 0 := by
  have hd := (series_deriv_zero 3).div (series_deriv_zero 1) (series_pos 1 le_rfl).ne'
  exact hd.congr_deriv (by norm_num [series_zero, Nat.factorial])

/-- Obydwie poprawki względem pierwszych wyrazów ustalonych w punkcie 4.1. -/
theorem higher_origin_limits :
    Tendsto (fun r : ℝ => (bpsH r - r / 3) / r ^ 3) (𝓝[>] 0) (𝓝 (-(1 / 45))) ∧
    Tendsto (fun r : ℝ => (bpsW r - 1 + r ^ 2 / 6) / r ^ 4) (𝓝[>] 0) (𝓝 (7 / 360)) := by
  have hs : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h.pow 2
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact pow_ne_zero 2 (Set.mem_Ioi.mp hr).ne'
  constructor
  · refine (higgsCoeff_deriv_zero.tendsto_slope.comp hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp := (Set.mem_Ioi.mp hr).ne'
    rw [Function.comp_apply, slope_def_field, sub_zero, higgsCoeff_zero, bpsH_factor]
    field_simp [hp]
  · have hd := (gaugeCoeff_deriv_zero.tendsto_slope.comp hs).neg
    rw [neg_neg] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp := (Set.mem_Ioi.mp hr).ne'
    rw [Function.comp_apply, slope_def_field, sub_zero, gaugeCoeff_zero, ← regularW_eq hp]
    field_simp [hp]
    linarith [regularW_factor r]

/-- Równanie dla współczynnika Higgsa, również w zerze. -/
theorem higgsCoeff_ode {r : ℝ} (hr : 0 ≤ r) :
    higgsCoeff (r ^ 2) + 2 * r ^ 2 * deriv higgsCoeff (r ^ 2) =
      gaugeCoeff (r ^ 2) * (1 + regularW r) := by
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa [Pi.pow_def] using! (hasDerivAt_id' r).pow 2
  have hf := (higgsCoeff_analytic (sq_nonneg r)).differentiableAt.hasDerivAt
  have hd := (hasDerivAt_id' r).mul (hf.comp r (h := fun x => x ^ 2) hs)
  have he : bpsH = fun x => x * higgsCoeff (x ^ 2) := funext bpsH_factor
  have hd' := (regular_first_order hr).2
  rw [he] at hd'
  have hu := hd.unique hd'
  simp only [Function.comp_apply, higgsSlope] at hu
  linarith

/-- Równanie dla współczynnika cechowania po usunięciu wspólnego czynnika `r`. -/
theorem gaugeCoeff_ode {r : ℝ} (hr : 0 ≤ r) :
    2 * gaugeCoeff (r ^ 2) + 2 * r ^ 2 * deriv gaugeCoeff (r ^ 2) =
      regularW r * higgsCoeff (r ^ 2) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    norm_num [gaugeCoeff_zero, regularW_zero, higgsCoeff_zero]
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa [Pi.pow_def] using! (hasDerivAt_id' r).pow 2
  have hg := (gaugeCoeff_analytic (sq_nonneg r)).differentiableAt.hasDerivAt
  have hd := hs.mul (hg.comp r (h := fun x => x ^ 2) hs)
  have hd' := (hasDerivAt_const r (1 : ℝ)).sub (regular_first_order hp.le).1
  have heq : (fun x => 1 - regularW x) = fun x => x ^ 2 * gaugeCoeff (x ^ 2) :=
    funext regularW_factor
  have hd'' : HasDerivAt (fun x => 1 - regularW x) (0 - -(regularW r * bpsH r)) r := hd'
  rw [heq] at hd''
  have hu := hd.unique hd''
  simp only [Function.comp_apply, bpsH_factor] at hu
  apply mul_left_cancel₀ hp.ne'
  linarith

/-- Współczynnik przy składowej `xᵢ x` gradientu kowariantnego. -/
def longitudinal (r : ℝ) : ℝ :=
  2 * deriv higgsCoeff (r ^ 2) + gaugeCoeff (r ^ 2) * higgsCoeff (r ^ 2)

/-- Współczynnik przy macierzy jednostkowej w bazie przestrzennej. -/
def transverse (r : ℝ) : ℝ := regularW r * higgsCoeff (r ^ 2)

/-- Składowa podłużna obliczona z krzywizny zgadza się z obliczoną z Higgsa. -/
theorem longitudinal_eq {r : ℝ} (hr : 0 ≤ r) :
    longitudinal r = -(2 * deriv gaugeCoeff (r ^ 2) + gaugeCoeff (r ^ 2) ^ 2) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    norm_num [longitudinal, higgsCoeff_deriv_zero.deriv, gaugeCoeff_deriv_zero.deriv,
      gaugeCoeff_zero, higgsCoeff_zero]
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  unfold longitudinal
  linear_combination higgsCoeff_ode hp.le + gaugeCoeff_ode hp.le -
    (gaugeCoeff (r ^ 2) + higgsCoeff (r ^ 2)) * regularW_factor r

/-- Wartość własna w kierunku radialnym jest rzeczywistą pochodną Higgsa. -/
theorem longitudinal_radial {r : ℝ} (hr : 0 ≤ r) :
    transverse r + longitudinal r * r ^ 2 = higgsSlope r := by
  unfold transverse longitudinal higgsSlope
  linear_combination higgsCoeff_ode hr - higgsCoeff (r ^ 2) * regularW_factor r

end SeedCore.L5_BPSProfiles
end

namespace SeedCore.L5_BPSProfiles

/-! ## Audyt zależności -/

#print axioms series
#print axioms series_expansion
#print axioms series_analytic
#print axioms series_hasSum
#print axioms series_split
#print axioms series_zero
#print axioms series_cosh
#print axioms series_sinh
#print axioms series_pos
#print axioms higgsCoeff
#print axioms gaugeCoeff
#print axioms regularW
#print axioms higgsCoeff_zero
#print axioms gaugeCoeff_zero
#print axioms regularW_zero
#print axioms bpsW_zero
#print axioms bpsH_zero
#print axioms regularW_eq
#print axioms regularW_factor
#print axioms bpsH_factor
#print axioms higgsCoeff_analytic
#print axioms gaugeCoeff_analytic
#print axioms regularW_analytic
#print axioms bpsH_analytic
#print axioms regularW_continuous
#print axioms bpsH_continuous
#print axioms sq_tendsto_zero
#print axioms bpsH_div_tendsto
#print axioms bpsW_deficit_tendsto
#print axioms origin_limits
#print axioms bpsW_tendsto_one_zero
#print axioms bpsH_deriv_zero
#print axioms regularW_deriv_zero
#print axioms term_bounds
#print axioms coeff_bounds
#print axioms profiles_bounds
#print axioms higgsSlope
#print axioms higgsSlope_eq
#print axioms regular_first_order
#print axioms regularW_bounds
#print axioms slope_bounds
#print axioms bpsH_strictMono
#print axioms regularW_strictAnti
#print axioms radialEnergy
#print axioms volumeDensity
#print axioms volumeDensity_zero
#print axioms volumeDensity_bounds
#print axioms volumeDensity_lt_center
#print axioms radialEnergy_zero
#print axioms radialEnergy_deriv
#print axioms radialEnergy_factor
#print axioms radialEnergy_bounds
#print axioms radialEnergy_pos
#print axioms volumeDensity_analytic
#print axioms radialEnergy_analytic
#print axioms volumeDensity_limit
#print axioms density_limits
#print axioms boundary_regular
#print axioms boundary_analytic
#print axioms boundary_zero
#print axioms boundary_deriv
#print axioms boundary_strictMono
#print axioms interval_energy_exact
#print axioms core_energy
#print axioms radialEnergy_integrable
#print axioms exterior_energy
#print axioms total_energy
#print axioms core_plus_exterior
#print axioms boundary_factor
#print axioms core_energy_cubic
#print axioms core_energy_cubic_limit
#print axioms normalized_density_zero
#print axioms series_deriv_zero
#print axioms higgsCoeff_deriv_zero
#print axioms gaugeCoeff_deriv_zero
#print axioms higher_origin_limits
#print axioms higgsCoeff_ode
#print axioms gaugeCoeff_ode
#print axioms longitudinal
#print axioms transverse
#print axioms longitudinal_eq
#print axioms longitudinal_radial

end SeedCore.L5_BPSProfiles
