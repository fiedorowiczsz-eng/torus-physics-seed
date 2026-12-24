import SeedCore.L5_BPSProfiles

/-!
# Lokalizacja ilościowa i asymptotyka

Dla dodatniego promienia wyrażenie `2 r exp(-r)` jest ścisłym ograniczeniem
dolnym profilu `W`. Współczynnik optymalny na każdej półosi `r ≥ a > 0`
wynika z dokładnego ilorazu. Pole cechowania zanika wykładniczo, a energia
zewnętrzna ma ogon kulombowski z poprawką wykładniczą.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSTail
open SeedCore.L5_BPSProfiles

open Filter Topology Real MeasureTheory
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-! ### Dokładny wzór i ostry zanik wykładniczy -/

/-- Dodatniość mianownika po wyłączeniu wykładnika rosnącego. -/
theorem exp_denom_pos {r : ℝ} (hr : 0 < r) : 0 < 1 - exp (-(2 * r)) := by
  rw [sub_pos, Real.exp_lt_one_iff]
  linarith

/-- Dokładny profil z poprawką względem wiodącego wyrazu wykładniczego. -/
theorem bpsW_exp_exact {r : ℝ} (hr : 0 < r) :
    bpsW r = 2 * r * exp (-r) / (1 - exp (-(2 * r))) := by
  have he : exp (-(2 * r)) = exp (-r) / exp r := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have hd : 0 < exp r - exp (-r) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  rw [eq_div_iff (exp_denom_pos hr).ne', bpsW, Real.sinh_eq, he]
  have hi : exp r * exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hd.ne', Real.exp_ne_zero]
  exact hi.symm

/-- Ścisłe odwrócenie proponowanej nierówności dla każdego `r > 0`. -/
theorem bpsW_exp_strict_lower {r : ℝ} (hr : 0 < r) :
    2 * r * exp (-r) < bpsW r := by
  rw [bpsW_exp_exact hr, lt_div_iff₀ (exp_denom_pos hr)]
  have hp : 0 < 2 * r * exp (-r) * exp (-(2 * r)) := by positivity
  linarith

/-- Dokładny iloraz względem `r exp(-r)`. -/
theorem bpsW_exp_ratio {r : ℝ} (hr : 0 < r) :
    bpsW r / (r * exp (-r)) = 2 / (1 - exp (-(2 * r))) := by
  rw [bpsW_exp_exact hr]
  field_simp [(exp_denom_pos hr).ne', hr.ne', Real.exp_ne_zero]

/-- Najmniejsza stała przed `r exp(-r)` na półosi `[a,∞)` jest osiągana w `a`. -/
theorem bpsW_exp_best {a C : ℝ} (ha : 0 < a) :
    (∀ r : ℝ, a ≤ r → bpsW r ≤ C * (r * exp (-r))) ↔ 2 / (1 - exp (-(2 * a))) ≤ C := by
  constructor
  · intro h
    rw [← bpsW_exp_ratio ha, div_le_iff₀ (by positivity)]
    exact h a le_rfl
  · intro h r hr
    have hp := ha.trans_le hr
    rw [← div_le_iff₀ (by positivity), bpsW_exp_ratio hp]
    exact (div_le_div_of_nonneg_left (by norm_num) (exp_denom_pos ha)
      (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _)).trans h

/-- Wygodna stała wymierna na półosi `r ≥ 1`. -/
theorem bpsW_exp_upper {r : ℝ} (hr : 1 ≤ r) :
    bpsW r ≤ (7 / 3) * (r * exp (-r)) := by
  refine (bpsW_exp_best (C := 7 / 3) (a := 1) zero_lt_one).mpr ?_ r hr
  have he : 7 ≤ exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  have hle : exp (-2) ≤ 1 / 7 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  rw [div_le_iff₀ (exp_denom_pos zero_lt_one), mul_one]
  linarith

/-- Granica `exp(-r)` dla promienia rosnącego do nieskończoności. -/
theorem exp_neg_limit : Tendsto (fun r : ℝ => exp (-r)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

/-- Wykładnicza skala z poprawką kwadratową. -/
theorem exp_neg_two_limit : Tendsto (fun r : ℝ => exp (-(2 * r))) atTop (𝓝 0) := by
  exact exp_neg_limit.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))

/-- Ostra stała asymptotyczna zaniku profilu cechowania. -/
theorem bpsW_exp_limit :
    Tendsto (fun r : ℝ => bpsW r / (r * exp (-r))) atTop (𝓝 2) := by
  have hd : Tendsto (fun r : ℝ => 1 - exp (-(2 * r))) atTop (𝓝 1) := by
    simpa using exp_neg_two_limit.const_sub (1 : ℝ)
  have ht : Tendsto (fun r : ℝ => 2 / (1 - exp (-(2 * r)))) atTop (𝓝 2) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (2 : ℝ))).div hd one_ne_zero
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (bpsW_exp_ratio hr).symm

/-- Granica pola cechowania. -/
theorem bpsW_atTop : Tendsto bpsW atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r * exp (-r)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine squeeze_zero' ?_ ?_ (by simpa using ht.const_mul (7 / 3 : ℝ))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (bpsW_bounds hr).1.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact bpsW_exp_upper hr

/-! ### Pole Higgsa i człon kulombowski -/

/-- Tożsamość bez ilorazu dwóch rosnących funkcji hiperbolicznych. -/
theorem bpsH_deficit {r : ℝ} (hr : 0 < r) :
    r * (1 - bpsH r) = 1 - bpsW r * exp (-r) := by
  have h : Real.cosh r = Real.sinh r + exp (-r) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [bpsH, bpsW, h]
  field_simp [hr.ne', (Real.sinh_pos_iff.mpr hr).ne']
  ring

/-- Żaden skończony promień nie osiąga próżni asymptotycznej. -/
theorem bpsH_lt_one {r : ℝ} (hr : 0 ≤ r) : bpsH r < 1 := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    rw [bpsH_zero]
    norm_num
  have hw := (bpsW_bounds hp).2
  have he : exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h : 0 < r * (1 - bpsH r) := by
    rw [bpsH_deficit hp, sub_pos]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hw).trans_lt he
  exact sub_pos.mp (pos_of_mul_pos_right h hp.le)

/-- Dokładna stała deficytu Higgsa w nieskończoności. -/
theorem bpsH_deficit_limit :
    Tendsto (fun r : ℝ => r * (1 - bpsH r)) atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => 1 - bpsW r * exp (-r)) atTop (𝓝 1) := by
    simpa using (bpsW_atTop.mul exp_neg_limit).const_sub (1 : ℝ)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (bpsH_deficit hr).symm

/-- Granica Higgsa potrzebna także dla normy pola trójwymiarowego. -/
theorem bpsH_atTop : Tendsto bpsH atTop (𝓝 1) := by
  have hd := bpsH_deficit_limit.div_atTop (tendsto_id (α := ℝ))
  have ht : Tendsto (fun r : ℝ => 1 - r * (1 - bpsH r) / r) atTop (𝓝 1) := by
    simpa using hd.const_sub (1 : ℝ)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [mul_div_cancel_left₀ _ hr.ne', sub_sub_cancel]

/-! ### Dokładna poprawka do ogona i jej granica -/

/-- Rozdzielenie dwóch poprawek wykładniczych do członu `1/R`. -/
theorem boundary_tail_identity {R : ℝ} (hR : 0 < R) :
    R * (1 - bpsBoundary R) = 1 + (R - 1) * bpsW R ^ 2 -
      bpsW R * exp (-R) * (1 - bpsW R ^ 2) := by
  unfold bpsBoundary
  linear_combination (1 - bpsW R ^ 2) * bpsH_deficit hR

/-- Ogon jest ściśle większy niż `1/R` już od `R = 2`. -/
theorem tail_gt_coulomb {R : ℝ} (hR : 2 ≤ R) : 1 / R < 1 - bpsBoundary R := by
  have hp : 0 < R := by linarith
  have hw := (bpsW_bounds hp).1
  have he := Real.exp_pos (-R)
  have hew : exp (-R) < bpsW R := by
    nlinarith [bpsW_exp_strict_lower hp]
  rw [div_lt_iff₀ hp, mul_comm, boundary_tail_identity hp]
  have h₁ : bpsW R * exp (-R) * (1 - bpsW R ^ 2) ≤ bpsW R * exp (-R) :=
    mul_le_of_le_one_right (mul_pos hw he).le (by nlinarith)
  have h₂ : bpsW R * exp (-R) < bpsW R ^ 2 := by nlinarith
  have h₃ : bpsW R ^ 2 ≤ (R - 1) * bpsW R ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  linarith

/-- Jawny błąd aproksymacji kulombowskiej poza kulą promienia `2`. -/
theorem tail_coulomb_error {R : ℝ} (hR : 2 ≤ R) :
    0 < 1 - bpsBoundary R - 1 / R ∧
    1 - bpsBoundary R - 1 / R ≤ (49 / 9) * R ^ 2 * exp (-(2 * R)) := by
  have hp : 0 < R := by linarith
  obtain ⟨hw, hw'⟩ := bpsW_bounds hp
  have h₀ : 0 ≤ bpsW R * exp (-R) * (1 - bpsW R ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith)
  have h₁ : R * (1 - bpsBoundary R) ≤ 1 + R * bpsW R ^ 2 := by
    rw [boundary_tail_identity hp]
    linarith [sq_nonneg (bpsW R)]
  have h₂ : 1 - bpsBoundary R - 1 / R ≤ bpsW R ^ 2 := by
    rw [sub_le_comm, le_div_iff₀ hp]
    linarith
  refine ⟨sub_pos.mpr (tail_gt_coulomb hR), h₂.trans ?_⟩
  have he : exp (-(2 * R)) = exp (-R) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc
    bpsW R ^ 2 ≤ ((7 / 3) * (R * exp (-R))) ^ 2 :=
      pow_le_pow_left₀ hw.le (bpsW_exp_upper (by linarith)) _
    _ = _ := by rw [he]; ring

/-- Współczynnik drugiego wyrazu asymptotyki ogona. -/
def tailCoeff (R : ℝ) : ℝ :=
  (1 - 1 / R) * (bpsW R / (R * exp (-R))) ^ 2 -
    (1 / R) ^ 2 * (bpsW R / (R * exp (-R))) * (1 - bpsW R ^ 2)

/-- Dokładne wyłączenie czynnika wykładniczego z reszty ogona. -/
theorem tail_factor {R : ℝ} (hR : 0 < R) :
    1 - bpsBoundary R - 1 / R = R ^ 2 * exp (-(2 * R)) * tailCoeff R := by
  have he : exp (-(2 * R)) = exp (-R) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [he, tailCoeff]
  field_simp [hR.ne', Real.exp_ne_zero]
  linear_combination boundary_tail_identity hR

/-- Granica współczynnika poprawki wykładniczej. -/
theorem tailCoeff_limit : Tendsto tailCoeff atTop (𝓝 4) := by
  have hi : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := ((hi.const_sub 1).mul (bpsW_exp_limit.pow 2)).sub
    (((hi.pow 2).mul bpsW_exp_limit).mul ((bpsW_atTop.pow 2).const_sub 1))
  rw [show (1 - 0 : ℝ) * 2 ^ 2 - 0 ^ 2 * 2 * (1 - 0 ^ 2) = 4 by norm_num] at ht
  exact ht

/-- Ostra druga asymptotyka rzeczywistej całki zewnętrznej. -/
theorem exterior_second_limit :
    Tendsto (fun R : ℝ =>
      ((∫ r in Set.Ioi R, radialEnergy r) - 1 / R) / (R ^ 2 * exp (-(2 * R))))
      atTop (𝓝 4) := by
  refine tailCoeff_limit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [exterior_energy hR.le, tail_factor hR, mul_div_cancel_left₀ _ (by positivity)]

/-- Stała kulombowska jest dokładnie równa jedynce. -/
theorem boundary_tail_limit :
    Tendsto (fun R : ℝ => R * (1 - bpsBoundary R)) atTop (𝓝 1) := by
  have hs : Tendsto (fun r : ℝ => r ^ 3 * exp (-(2 * r))) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).mul exp_neg_limit
    rw [mul_zero] at ht
    refine ht.congr fun r => ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have ht : Tendsto (fun R : ℝ => 1 + R ^ 3 * exp (-(2 * R)) * tailCoeff R) atTop (𝓝 1) := by
    simpa using (hs.mul tailCoeff_limit).const_add (1 : ℝ)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hc := tail_factor hR
  field_simp [hR.ne'] at hc
  rw [mul_comm R 2] at hc
  linarith

/-- Żądana asymptotyka dla całki na przedziale od zera. -/
theorem core_tail_limit :
    Tendsto (fun R : ℝ => R * (1 - ∫ r in (0 : ℝ)..R, radialEnergy r)) atTop (𝓝 1) := by
  refine boundary_tail_limit.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [core_energy hR]

end SeedCore.L5_BPSTail
end

/-!
## Jawny promień lokalizacji

Porównanie szeregu `sinh²(r)/r²` z wielomianem stopnia szóstego wystarcza do
uzyskania `R (1 - E([0,R])) ≤ 19/15` na całej półosi. Dwa certyfikaty
wielomianowe są jawnymi sumami nieujemnych składników.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSTail
open SeedCore.L5_BPSProfiles

open Filter Topology Real MeasureTheory
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-! ### Dolne oszacowanie odwrotności kwadratu profilu -/

/-- Pierwsze cztery wyrazy rozwinięcia `sinh²(r)/r²`. -/
private def lowerPoly (r : ℝ) : ℝ := 1 + r ^ 2 / 3 + 2 * r ^ 4 / 45 + r ^ 6 / 315

/-- Dodatniość wielomianu potrzebna przy mnożeniu nierówności. -/
private theorem lowerPoly_pos (r : ℝ) : 0 < lowerPoly r := by
  unfold lowerPoly
  positivity

/-- Pominięte wyrazy szeregu są nieujemne. -/
private theorem lowerPoly_mul_sq {r : ℝ} (hr : 0 < r) : lowerPoly r * bpsW r ^ 2 ≤ 1 := by
  have hc : 2 * Real.sinh r ^ 2 + 1 = series 0 ((2 * r) ^ 2) := by
    rw [series_cosh, Real.cosh_two_mul, Real.cosh_sq]
    ring
  rw [series_split 0, series_split 2, series_split 4, series_split 6, series_split 8] at hc
  norm_num [Nat.factorial] at hc
  rw [bpsW, div_pow, ← mul_div_assoc, div_le_one (sq_pos_of_pos (Real.sinh_pos_iff.mpr hr))]
  unfold lowerPoly
  have h : 0 ≤ r ^ 10 * series 10 ((2 * r) ^ 2) :=
    mul_nonneg (by positivity) (series_pos 10 (sq_nonneg _)).le
  linarith

/-- Wielomianowa kontrola deficytu profilu cechowania. -/
private theorem deficit_poly (r : ℝ) (hr : 0 < r) :
    1 ≤ (1 - r ^ 2 * (4 - r) / 12) * lowerPoly r := by
  let u := r - 2
  have h : 0 ≤ 19 + 20 * (u - 1) ^ 2 +
      u ^ 2 * ((u ^ 2 + 4 * u) ^ 2 + 17 * (u + 2) ^ 2 + u ^ 2 + 9) := by positivity
  have h' := mul_nonneg (pow_nonneg hr.le 3) h
  unfold lowerPoly
  dsimp only [u] at h'
  linarith

/-- Dolne ograniczenie `1-W²` stosowane tam, gdzie sama dodatniość jest za słaba. -/
theorem bpsW_sq_deficit_lower {r : ℝ} (hr : 0 < r) :
    r ^ 2 * (4 - r) / 12 ≤ 1 - bpsW r ^ 2 := by
  rw [le_sub_comm]
  apply (mul_le_mul_iff_left₀ (lowerPoly_pos r)).mp
  rw [mul_comm (bpsW r ^ 2)]
  exact (lowerPoly_mul_sq hr).trans (deficit_poly r hr)

/-- Certyfikat wielomianowy dla stałej `4/15` ponad człon kulombowski. -/
private theorem radius_poly {r : ℝ} (hr : 1 ≤ r) :
    r - 1 - r * (4 - r) / 28 ≤ (4 / 15) * lowerPoly r := by
  let u := r - 2
  have hu : 0 ≤ u + 1 := by dsimp only [u]; linarith
  have h : 0 ≤ 160 * (6 * u - 1) ^ 2 + (10 * u - 1) ^ 2 + 9 * u ^ 2 + 7 +
      4352 * u ^ 2 * (u + 1) + 992 * u ^ 4 + 192 * u ^ 4 * (u + 1) + 16 * u ^ 6 := by
    positivity
  unfold lowerPoly
  dsimp only [u] at h
  linarith

/-- Ujemna poprawka w ścisłej tożsamości brzegowej daje lepszą stałą. -/
private theorem correction_lower {r : ℝ} (hr : 1 ≤ r) :
    r * (4 - r) / 28 * bpsW r ^ 2 ≤ bpsW r * exp (-r) * (1 - bpsW r ^ 2) := by
  have hp : 0 < r := by linarith
  obtain ⟨hw, hw'⟩ := bpsW_bounds hp
  have he : 3 / 7 * bpsW r ≤ r * exp (-r) := by linarith [bpsW_exp_upper hr]
  have h₁ := mul_le_mul_of_nonneg_left (bpsW_sq_deficit_lower hp)
    (show 0 ≤ 3 / 7 * bpsW r by positivity)
  have h₂ := mul_le_mul_of_nonneg_right he (show 0 ≤ 1 - bpsW r ^ 2 by nlinarith)
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) hw.le
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

/-! ### Oszacowanie całki i jawna lokalizacja -/

/-- Ilościowy ogon z małą stałą na `R ≥ 1`. -/
theorem boundary_tail_le_of_one_le {R : ℝ} (hR : 1 ≤ R) :
    1 - bpsBoundary R ≤ (19 / 15) / R := by
  have hp : 0 < R := by linarith
  rw [le_div_iff₀ hp, mul_comm, boundary_tail_identity hp]
  have h₁ := mul_le_mul_of_nonneg_right (radius_poly hR) (sq_nonneg (bpsW R))
  have h₂ := lowerPoly_mul_sq hp
  linarith [correction_lower hR]

/-- W każdej skończonej kuli o dodatnim promieniu mieści się ściśle od zera do jednej
jednostki masy. W szczególności profil nie ma zwartego nośnika. -/
theorem boundary_bounds {R : ℝ} (hR : 0 < R) : 0 < bpsBoundary R ∧ bpsBoundary R < 1 := by
  obtain ⟨hh, hw⟩ := profiles_bounds hR
  unfold bpsBoundary
  constructor
  · exact mul_pos hh.1 (by nlinarith [hw.1, hw.2])
  · exact (mul_le_of_le_one_right hh.1.le (by nlinarith)).trans_lt (bpsH_lt_one hR.le)

/-- Oszacowanie działa dla każdego `R > 0`, również poniżej jedności. -/
theorem boundary_tail_le {R : ℝ} (hR : 0 < R) :
    1 - bpsBoundary R ≤ (19 / 15) / R := by
  rcases le_total 1 R with h | h
  · exact boundary_tail_le_of_one_le h
  · rw [le_div_iff₀ hR]
    nlinarith [(boundary_bounds hR).1]

/-- Dwie równoważne miary ogona oraz ich wspólne ograniczenie. -/
theorem tail_integral_bounds {R : ℝ} (hR : 0 < R) :
    (∫ r in Set.Ioi R, radialEnergy r) = 1 - (∫ r in (0 : ℝ)..R, radialEnergy r) ∧
    0 < (∫ r in Set.Ioi R, radialEnergy r) ∧
    (∫ r in Set.Ioi R, radialEnergy r) ≤ (19 / 15) / R := by
  rw [exterior_energy hR.le, core_energy hR.le]
  exact ⟨rfl, sub_pos.mpr (boundary_bounds hR).2, boundary_tail_le hR⟩

/-- Jawny skończony promień dla dowolnej tolerancji dodatniej. -/
def localizationRadius (ε : ℝ) : ℝ := (19 / 15) / ε

/-- Dodatniość jawnego promienia. -/
theorem localizationRadius_pos {ε : ℝ} (hε : 0 < ε) : 0 < localizationRadius ε := by
  unfold localizationRadius
  positivity

/-- Dla każdego większego promienia obie rzeczywiste całki spełniają zadane progi. -/
theorem quantitative_localization {ε R : ℝ} (hε : 0 < ε) (hR : localizationRadius ε ≤ R) :
    1 - ε ≤ (∫ r in (0 : ℝ)..R, radialEnergy r) ∧
    (∫ r in Set.Ioi R, radialEnergy r) ≤ ε := by
  have hp := (localizationRadius_pos hε).trans_le hR
  have h : (19 / 15) / R ≤ ε := by
    unfold localizationRadius at hR
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ hε).mp hR
  have ht := (boundary_tail_le hp).trans h
  rw [exterior_energy hp.le, core_energy hp.le]
  exact ⟨by linarith, ht⟩

/-- W szczególności wystarcza dokładnie promień `R(ε) = 19/(15 ε)`. -/
theorem localization_at_radius {ε : ℝ} (hε : 0 < ε) :
    0 < localizationRadius ε ∧
    1 - ε ≤ (∫ r in (0 : ℝ)..localizationRadius ε, radialEnergy r) ∧
    (∫ r in Set.Ioi (localizationRadius ε), radialEnergy r) ≤ ε :=
  ⟨localizationRadius_pos hε, quantitative_localization hε le_rfl⟩

end SeedCore.L5_BPSTail
end

/-!
## Prawie minimalny promień z wykładniczo małym błędem

Dla `0 < ε ≤ 1/2` oznaczmy `x = 1/ε`. Dokładny promień zawartości
`1-ε` jest większy od `x` i nie przekracza `x + x(x-1) W(x)²`.
Szerokość tego przedziału jest asymptotycznie równa `4 x⁴ exp(-2x)`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSTail
open SeedCore.L5_BPSProfiles

open Filter Topology Real MeasureTheory
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Dodatnia część poprawki w tożsamości brzegowej maleje od `r = 2`. -/
theorem correction_strictAnti :
    StrictAntiOn (fun r : ℝ => (r - 1) * regularW r ^ 2) (Set.Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 2)
    (((continuous_id.sub continuous_const).mul (regularW_continuous.pow 2)).continuousOn) ?_
  intro r hr
  rw [interior_Ici, Set.mem_Ioi] at hr
  have hp : 0 < r := by linarith
  have hw := (regularW_bounds r).1
  have hh : r - 1 < r * bpsH r := by
    have hg : 0 < bpsW r * exp (-r) := mul_pos (bpsW_bounds hp).1 (exp_pos _)
    linarith [bpsH_deficit hp]
  have hlt : 1 < 2 * (r - 1) * bpsH r := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    have h := mul_lt_mul_of_pos_left hh (show 0 < 2 * (r - 1) by linarith)
    nlinarith
  have hd : HasDerivAt (fun s : ℝ => (s - 1) * regularW s ^ 2)
      (regularW r ^ 2 * (1 - 2 * (r - 1) * bpsH r)) r := by
    refine (((hasDerivAt_id' r).sub_const 1).mul ((regular_first_order hp.le).1.pow 2)).congr_deriv ?_
    norm_num
    ring
  rw [hd.deriv]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hw) (by linarith)

/-- Oszacowanie dowolnego większego promienia przy użyciu jednego pomiaru profilu `W`. -/
theorem upper_tail_from_profile {x R : ℝ} (hx : 2 ≤ x) (hR : x ≤ R) :
    R * (1 - bpsBoundary R) ≤ 1 + (x - 1) * bpsW x ^ 2 := by
  have xp : 0 < x := by linarith
  have rp := xp.trans_le hR
  have hc := correction_strictAnti.antitoneOn (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (hx.trans hR)) hR
  simp only [regularW_eq xp.ne', regularW_eq rp.ne'] at hc
  obtain ⟨hw, hw'⟩ := bpsW_bounds rp
  have hn : 0 ≤ bpsW R * exp (-R) * (1 - bpsW R ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith)
  rw [boundary_tail_identity rp]
  linarith

/-- Promień dla małych tolerancji, asymptotycznie optymalny z dokładnością bezwzględną. -/
def refinedRadius (ε : ℝ) : ℝ :=
  let x := 1 / ε
  x + x * (x - 1) * bpsW x ^ 2

/-- Poprawiony promień leży nad granicą kulombowską. -/
theorem refinedRadius_lower {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 2) :
    1 / ε < refinedRadius ε := by
  have hx : 2 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hw := (bpsW_bounds (show 0 < 1 / ε by positivity)).1
  unfold refinedRadius
  dsimp only
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (by positivity) (by linarith)) (sq_pos_of_pos hw))

/-- Dla małych tolerancji w miejsce globalnego oszacowania można użyć
promienia wyznaczonego przez wartość `W(1/ε)`. -/
theorem refined_localization {ε R : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 2)
    (hR : refinedRadius ε ≤ R) :
    1 - ε ≤ (∫ r in (0 : ℝ)..R, radialEnergy r) ∧
    (∫ r in Set.Ioi R, radialEnergy r) ≤ ε := by
  have hx : 2 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hr := (refinedRadius_lower hε hs).le.trans hR
  have hp : 0 < R := by linarith
  have hb : 1 + (1 / ε - 1) * bpsW (1 / ε) ^ 2 = refinedRadius ε * ε := by
    unfold refinedRadius
    dsimp only
    field_simp [hε.ne']
  have ht := upper_tail_from_profile hx hr
  rw [hb] at ht
  have hd : 1 - bpsBoundary R ≤ ε := by
    apply (mul_le_mul_iff_right₀ hp).mp
    exact ht.trans (mul_le_mul_of_nonneg_right hR hε.le)
  rw [core_energy hp.le, exterior_energy hp.le]
  exact ⟨by linarith, hd⟩

/-- Każdy promień osiągający wymaganą frakcję przekracza `1/ε` dla `ε ≤ 1/2`. -/
theorem necessary_radius {ε R : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 2) (hR : 0 ≤ R)
    (hc : 1 - ε ≤ ∫ r in (0 : ℝ)..R, radialEnergy r) : 1 / ε < R := by
  have hx : 2 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have ht := tail_gt_coulomb hx
  rw [one_div_one_div] at ht
  rw [core_energy hR] at hc
  by_contra! h
  have hm := boundary_strictMono.monotoneOn (Set.mem_Ici.mpr hR) (Set.mem_Ici.mpr (hR.trans h)) h
  linarith

/-- Istnienie i jednoznaczność rzeczywistego promienia danej zawartości energii. -/
theorem unique_mass_radius {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) :
    ∃! R : ℝ, 0 ≤ R ∧ (∫ r in (0 : ℝ)..R, radialEnergy r) = 1 - ε := by
  have hp := localizationRadius_pos hε
  have hu := (localization_at_radius hε).2.1
  rw [core_energy hp.le] at hu
  have hc : Continuous bpsBoundary :=
    continuous_iff_continuousAt.mpr fun r => (boundary_analytic r).continuousAt
  obtain ⟨R, hr, he⟩ := intermediate_value_Icc hp.le hc.continuousOn
    (show 1 - ε ∈ Set.Icc (bpsBoundary 0) (bpsBoundary (localizationRadius ε))
      from ⟨by rw [boundary_zero]; linarith, hu⟩)
  refine ⟨R, ⟨hr.1, by rw [core_energy hr.1, he]⟩, ?_⟩
  rintro r ⟨hr', he'⟩
  rw [core_energy hr'] at he'
  exact boundary_strictMono.injOn (Set.mem_Ici.mpr hr') (Set.mem_Ici.mpr hr.1) (he'.trans he.symm)

/-- Dwustronne ujęcie dokładnego promienia. -/
theorem mass_radius_window {ε R : ℝ} (hε : 0 < ε) (hs : ε ≤ 1 / 2) (hR : 0 ≤ R)
    (hc : (∫ r in (0 : ℝ)..R, radialEnergy r) = 1 - ε) :
    1 / ε < R ∧ R ≤ refinedRadius ε := by
  refine ⟨necessary_radius hε hs hR hc.ge, ?_⟩
  have hp := (show 0 < 1 / ε by positivity).trans (refinedRadius_lower hε hs)
  have ht := (refined_localization hε hs le_rfl).1
  rw [core_energy hp.le] at ht
  rw [core_energy hR] at hc
  by_contra! h
  have hm := boundary_strictMono (Set.mem_Ici.mpr hp.le) (Set.mem_Ici.mpr hR) h
  linarith

/-- Szerokość przedziału ma dokładną skalę `4 x⁴ exp(-2x)` przy `x = 1/ε → ∞`. -/
theorem refined_width_asymptotic :
    Tendsto (fun x : ℝ => (refinedRadius (1 / x) - x) / (x ^ 4 * exp (-(2 * x))))
      atTop (𝓝 4) := by
  have hi : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := (hi.const_sub 1).mul (bpsW_exp_limit.pow 2)
  rw [show (1 - 0 : ℝ) * 2 ^ 2 = 4 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have he : exp (-(2 * x)) = exp (-x) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  dsimp only [refinedRadius]
  rw [one_div_one_div, he]
  field_simp [hx.ne', Real.exp_ne_zero]
  ring

/-- Błąd bezwzględny jawnego przybliżenia promienia dąży do zera. -/
theorem refined_width_limit :
    Tendsto (fun ε : ℝ => refinedRadius ε - 1 / ε) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => x ^ 4 * exp (-(2 * x))) atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).mul exp_neg_limit
    rw [mul_zero] at ht
    refine ht.congr fun x => ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have ht := refined_width_asymptotic.mul he
  rw [mul_zero] at ht
  have hs : Tendsto (fun x : ℝ => refinedRadius (1 / x) - x) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_mul_cancel₀ _ (by positivity)]
  simpa [Function.comp_def, one_div] using hs.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

/-! ### Optymalny promień rzeczywistej całki -/

/-- Jedyny promień zawartości `1-ε` dla `0 < ε ≤ 1`. Wartość poza tym zakresem
jest umownie zerowa i nie występuje w twierdzeniach o lokalizacji. -/
def massRadius (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε ≤ 1 then (unique_mass_radius h.1 h.2).exists.choose else 0

/-- Promień optymalny jest określony bezpośrednio przez całkę energii. -/
theorem massRadius_spec {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) :
    0 ≤ massRadius ε ∧ (∫ r in (0 : ℝ)..massRadius ε, radialEnergy r) = 1 - ε := by
  rw [massRadius, dite_eq_left (And.intro hε hs)]
  exact (unique_mass_radius hε hs).exists.choose_spec

/-- Osiągnięcie progu zawartości jest równoważne przekroczeniu optymalnego promienia. -/
theorem massRadius_le_iff {ε R : ℝ} (hε : 0 < ε) (hs : ε ≤ 1) (hR : 0 ≤ R) :
    massRadius ε ≤ R ↔ 1 - ε ≤ ∫ r in (0 : ℝ)..R, radialEnergy r := by
  obtain ⟨hp, he⟩ := massRadius_spec hε hs
  rw [core_energy hp] at he
  rw [core_energy hR, ← he]
  exact (boundary_strictMono.le_iff_le (Set.mem_Ici.mpr hp) (Set.mem_Ici.mpr hR)).symm

/-- Większa tolerancja daje ściśle mniejszy promień. -/
theorem massRadius_strictAnti : StrictAntiOn massRadius (Set.Ioc 0 1) := by
  intro ε hε δ hδ hlt
  obtain ⟨hp, he⟩ := massRadius_spec hε.1 hε.2
  obtain ⟨hq, hd⟩ := massRadius_spec hδ.1 hδ.2
  rw [core_energy hp] at he
  rw [core_energy hq] at hd
  apply (boundary_strictMono.lt_iff_lt (Set.mem_Ici.mpr hq) (Set.mem_Ici.mpr hp)).mp
  rw [he, hd]
  linarith

/-- Po zapisaniu `x = 1/ε` optymalny promień mieści się w przedziale z poprawką. -/
theorem massRadius_inverse_bounds {x : ℝ} (hx : 2 ≤ x) :
    x < massRadius (1 / x) ∧ massRadius (1 / x) ≤ refinedRadius (1 / x) := by
  have hp : 0 < x := by linarith
  have hε : 0 < 1 / x := by positivity
  have hs : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
  obtain ⟨hr, he⟩ := massRadius_spec hε (by linarith)
  simpa only [one_div_one_div] using mass_radius_window hε hs hr he

/-- Bezwzględna różnica między optymalnym promieniem i `1/ε` dąży do zera. -/
theorem massRadius_error_limit :
    Tendsto (fun x : ℝ => massRadius (1 / x) - x) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝[>] 0) := by
    simpa [one_div] using (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have hu : Tendsto (fun x : ℝ => refinedRadius (1 / x) - x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div_one_div] using refined_width_limit.comp hi
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact sub_nonneg.mpr (massRadius_inverse_bounds hx).1.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact sub_le_sub (massRadius_inverse_bounds hx).2 (le_refl x)

/-- Tożsamość dla błędu optymalnego promienia po odwróceniu tożsamości ogona. -/
private theorem inverse_tail_factor {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (he : bpsBoundary R = 1 - 1 / x) :
    (R - x) / (x ^ 4 * exp (-(2 * x))) =
      (R / x) ^ 3 * exp (-(2 * (R - x))) * tailCoeff R := by
  have ht := tail_factor hR
  rw [he, sub_sub_cancel] at ht
  have hd : R - x = x * R ^ 3 * exp (-(2 * R)) * tailCoeff R := by
    calc
      R - x = x * R * (1 / x - 1 / R) := by field_simp [hx.ne', hR.ne']
      _ = _ := by rw [ht]; ring
  have he' : exp (-(2 * (R - x))) = exp (-(2 * R)) / exp (-(2 * x)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [he', hd]
  field_simp [hx.ne', Real.exp_ne_zero]

/-- Lepszy promień jawny ma nawet ten sam pierwszy wyraz poprawki wykładniczej
co ścisłe minimum. Dla `x = 1/ε` poprawka wynosi asymptotycznie `4 x⁴ exp(-2x)`. -/
theorem massRadius_asymptotic :
    Tendsto (fun x : ℝ => (massRadius (1 / x) - x) / (x ^ 4 * exp (-(2 * x))))
      atTop (𝓝 4) := by
  have hr : Tendsto (fun x : ℝ => massRadius (1 / x)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (massRadius_inverse_bounds hx).1.le
  have hq : Tendsto (fun x : ℝ => massRadius (1 / x) / x) atTop (𝓝 1) := by
    have ht := (massRadius_error_limit.div_atTop (tendsto_id (α := ℝ))).add_const 1
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [id]
    field_simp [hx.ne']
    ring
  have he : Tendsto (fun x : ℝ => exp (-(2 * (massRadius (1 / x) - x)))) atTop (𝓝 1) := by
    simpa using (massRadius_error_limit.const_mul 2).neg.rexp
  have ht := ((hq.pow 3).mul he).mul (tailCoeff_limit.comp hr)
  rw [one_pow, one_mul, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hp : 0 < x := by linarith
  have hs : 1 / x ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  obtain ⟨hR, hE⟩ := massRadius_spec (by positivity) hs
  rw [core_energy hR] at hE
  exact (inverse_tail_factor hp (hp.trans (massRadius_inverse_bounds hx).1) hE).symm

/-! ### Co dokładnie oznacza ogon kulombowski -/

/-- Dodatkowy czynnik promienia nie niweczy wykładniczego zaniku `W`. -/
theorem r_mul_bpsW_atTop : Tendsto (fun r : ℝ => r * bpsW r) atTop (𝓝 0) := by
  have ht := bpsW_exp_limit.mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  field_simp [hr.ne', Real.exp_ne_zero]

/-- Gęstość objętościowa ma ścisłą asymptotykę `ρ(r) ∼ r⁻⁴`. -/
theorem volumeDensity_atTop :
    Tendsto (fun r : ℝ => r ^ 4 * volumeDensity r) atTop (𝓝 1) := by
  have hg := ((bpsW_atTop.pow 2).const_sub 1).pow 2
  have hh := ((r_mul_bpsW_atTop.mul bpsH_atTop).pow 2).const_mul 2
  have ht := hg.add hh
  rw [show (1 - 0 ^ 2 : ℝ) ^ 2 + 2 * (0 * 1) ^ 2 = 1 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [volumeDensity, higgsSlope_eq hr.ne', regularW_eq hr.ne', bpsH_factor]
  field_simp [hr.ne']

/-- Skończona całkowita energia nie pociąga za sobą skończonego pierwszego
momentu względem promienia. Dowód wykorzystuje dolną granicę ogona. -/
theorem radial_first_moment_diverges :
    ¬ IntegrableOn (fun r => r * radialEnergy r) (Set.Ioi (0 : ℝ)) := by
  intro hi
  have ht : Tendsto (fun R : ℝ => ∫ r in Set.Ioi R, r * radialEnergy r) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨R, hR, hsmall⟩ :=
    ((eventually_ge_atTop (2 : ℝ)).and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  have hp : 0 < R := by linarith
  have hs : Set.Ioi R ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi hp.le
  have hc : IntegrableOn (fun r => R * radialEnergy r) (Set.Ioi R) :=
    Integrable.const_mul (radialEnergy_integrable.mono_set hs) _
  have hm := setIntegral_mono_on hc (hi.mono_set hs) measurableSet_Ioi
    (fun r hr => mul_le_mul_of_nonneg_right (Set.mem_Ioi.mp hr).le (radialEnergy_bounds r).1)
  rw [integral_const_mul, exterior_energy hp.le] at hm
  have hgt := (div_lt_iff₀ hp).mp (tail_gt_coulomb hR)
  change (∫ r in Set.Ioi R, r * radialEnergy r) < 1 at hsmall
  linarith

end SeedCore.L5_BPSTail
end

/-!
## Klasyfikacja radialnych rozwiązań BPS o jednostkowym członie brzegowym

Zakładamy tylko równania pierwszego rzędu na otwartej półosi i dwie granice
iloczynu `Q = h (1 - w²)`. Z twierdzenia o wartości średniej na `[x,2x]`
wynika istnienie punktów, w których `h → 1` i `w → 0`. Zmienne
`v = h + 1/r`, `u = w/r` spełniają `v' = -u²`, `u' = -u v`. Stała
`v² - u²` wynosi więc jeden. Warunek w początku usuwa przesunięcie rozwiązania
równania Riccatiego. Pozostaje dokładnie jeden wspólny dla całej półosi znak `w`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_BPSTail
open SeedCore.L5_BPSProfiles

open Filter Topology Real
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Równania radialne BPS z rzeczywistymi pochodnymi na otwartej półosi. -/
def RadialBPS (w h : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    HasDerivAt w (-(w r * h r)) r ∧ HasDerivAt h ((1 - w r ^ 2) / r ^ 2) r

/-- Człon brzegowy dla dowolnej pary profili. -/
def profileBoundary (w h : ℝ → ℝ) (r : ℝ) : ℝ := h r * (1 - w r ^ 2)

/-- Pochodna członu brzegowego na rozwiązaniu równań pierwszego rzędu. -/
private def boundarySlope (w h : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((1 - w r ^ 2) / r) ^ 2 + 2 * w r ^ 2 * h r ^ 2

variable {w h : ℝ → ℝ}

/-- Ścisłe obliczenie pochodnej po podstawieniu równań. -/
private theorem radial_boundary_deriv (hb : RadialBPS w h) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (profileBoundary w h) (boundarySlope w h r) r := by
  obtain ⟨dw, dh⟩ := hb r hr
  refine (dh.mul ((dw.pow 2).const_sub 1)).congr_deriv ?_
  unfold boundarySlope
  simp only [Pi.pow_apply]
  field_simp [hr.ne']
  ring

/-- Na każdym przedziale podwojenia promienia można zmierzyć dokładny średni przyrost. -/
private theorem radial_slope_sample (hb : RadialBPS w h) (x : ℝ) :
    ∃ r : ℝ, 0 < x → x < r ∧ r < 2 * x ∧
      x * boundarySlope w h r = profileBoundary w h (2 * x) - profileBoundary w h x := by
  by_cases hx : 0 < x
  · have hc : ContinuousOn (profileBoundary w h) (Set.Icc x (2 * x)) :=
      fun _ ht => (radial_boundary_deriv hb (hx.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (profileBoundary w h) (boundarySlope w h)
      (by linarith : x < 2 * x) hc (fun _ ht => radial_boundary_deriv hb (hx.trans ht.1))
    rw [show 2 * x - x = x by ring, eq_div_iff hx.ne', mul_comm] at he
    exact ⟨r, fun _ => ⟨hr.1, hr.2, he⟩⟩
  · exact ⟨0, fun hp => (hx hp).elim⟩

/-- Oszacowanie różnicy między polem Higgsa a członem brzegowym w punkcie średniego
przyrostu. Nie zakładamy z góry ograniczoności żadnego z profili. -/
private theorem sample_estimate {x r : ℝ} (hx : 1 ≤ x) (hr : x < r) (hr' : r < 2 * x)
    (hs : x * boundarySlope w h r ≤ 1) :
    (h r - profileBoundary w h r) ^ 2 ≤ 2 * (x * boundarySlope w h r) := by
  have hp : 0 < r := by linarith
  have hg : x * ((1 - w r ^ 2) / r) ^ 2 ≤ x * boundarySlope w h r := by
    unfold boundarySlope
    have hu : 0 ≤ x * (2 * w r ^ 2 * h r ^ 2) := by positivity
    linarith
  have hc : ((1 - w r ^ 2) / r) ^ 2 ≤ 1 :=
    (le_mul_of_one_le_left (sq_nonneg _) hx).trans (hg.trans hs)
  have hl : -1 ≤ (1 - w r ^ 2) / r := by nlinarith
  rw [le_div_iff₀ hp] at hl
  have hw : w r ^ 2 ≤ 4 * x := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hw (show 0 ≤ w r ^ 2 * h r ^ 2 by positivity)
  have h₂ : 0 ≤ x * ((1 - w r ^ 2) / r) ^ 2 := by positivity
  unfold profileBoundary boundarySlope
  linarith

/-- Same równania i granica iloczynu w nieskończoności wyznaczają rodzinę punktów
o granicach składowych równych wartościom próżniowym. -/
theorem radial_vacuum_samples (hb : RadialBPS w h)
    (hi : Tendsto (profileBoundary w h) atTop (𝓝 1)) :
    ∃ z : ℝ → ℝ, Tendsto z atTop atTop ∧
      Tendsto (fun x => h (z x)) atTop (𝓝 1) ∧ Tendsto (fun x => w (z x)) atTop (𝓝 0) := by
  choose z hz using radial_slope_sample hb
  have ht : Tendsto z atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hz x hx).1.le
  have hd : Tendsto (fun x : ℝ => profileBoundary w h (2 * x) - profileBoundary w h x)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hi.comp (tendsto_id.const_mul_atTop
      (by norm_num : (0 : ℝ) < 2))).sub hi
  have hdiff : Tendsto (fun x => h (z x) - profileBoundary w h (z x)) atTop (𝓝 0) := by
    have hu := (hd.const_mul 2).sqrt
    rw [mul_zero, Real.sqrt_zero] at hu
    refine squeeze_zero_norm' ?_ hu
    filter_upwards [eventually_ge_atTop (1 : ℝ), hd.eventually (gt_mem_nhds zero_lt_one)]
      with x hx hsmall
    obtain ⟨h₁, h₂, he⟩ := hz x (by linarith)
    rw [← he] at hsmall
    rw [Real.norm_eq_abs, ← he]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact sample_estimate hx h₁ h₂ hsmall.le
  have hh : Tendsto (fun x => h (z x)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hdiff.add (hi.comp ht)
  refine ⟨z, ht, hh, ?_⟩
  have hw := ((hi.comp ht).div hh one_ne_zero).const_sub 1
  rw [div_one, sub_self] at hw
  have hu := hw.sqrt
  rw [Real.sqrt_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hh.eventually (lt_mem_nhds zero_lt_one)] with x hx
  rw [Real.norm_eq_abs, Pi.div_apply, Function.comp_apply, profileBoundary, mul_div_cancel_left₀ _ hx.ne',
    sub_sub_cancel, Real.sqrt_sq_eq_abs]

/-! ### Pierwsza całka i zachowanie w początku -/

/-- Na spójnej półosi funkcja o zerowej pochodnej ma wszędzie jedną wartość. -/
private theorem radial_constant {f : ℝ → ℝ} (hd : ∀ r : ℝ, 0 < r → HasDerivAt f 0 r)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : f r = f t :=
  (show IsOpen (Set.Ioi (0 : ℝ)) from isOpen_Ioi).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hr ht

/-- Równania po przesunięciu Higgsa i podzieleniu profilu cechowania przez promień. -/
private theorem radial_reduced_deriv (hb : RadialBPS w h) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => h t + 1 / t) (-((w r / r) ^ 2)) r ∧
    HasDerivAt (fun t => w t / t) (-(w r / r * (h r + 1 / r))) r := by
  obtain ⟨dw, dh⟩ := hb r hr
  constructor
  · refine (dh.add ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id' r) hr.ne')).congr_deriv ?_
    field_simp [hr.ne']
    ring
  · refine (dw.div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
    field_simp [hr.ne']
    ring

/-- Równania i granica członu brzegowego w nieskończoności wymuszają dodatnią
gałąź równania Riccatiego i dokładną wartość pierwszej całki. -/
theorem radial_invariant (hb : RadialBPS w h)
    (hi : Tendsto (profileBoundary w h) atTop (𝓝 1)) {r : ℝ} (hr : 0 < r) :
    1 ≤ h r + 1 / r ∧ (h r + 1 / r) ^ 2 - (w r / r) ^ 2 = 1 := by
  obtain ⟨z, hz, hh, hw⟩ := radial_vacuum_samples hb hi
  have hv : Tendsto (fun x => h (z x) + 1 / z x) atTop (𝓝 1) := by
    simpa [Pi.div_def] using hh.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hz)
  have hu : Tendsto (fun x => w (z x) / z x) atTop (𝓝 0) := hw.div_atTop hz
  have hd (t : ℝ) (ht : 0 < t) := (radial_reduced_deriv hb ht).1
  constructor
  · have hm : AntitoneOn (fun t => h t + 1 / t) (Set.Ioi 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (f' := fun t => -((w t / t) ^ 2))
        (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
      exact fun _ _ => neg_nonpos.mpr (sq_nonneg _)
    apply le_of_tendsto hv
    filter_upwards [hz.eventually (eventually_ge_atTop r)] with x hx
    exact hm hr (hr.trans_le hx) hx
  · have hc (t : ℝ) (ht : 0 < t) :
        HasDerivAt (fun s => (h s + 1 / s) ^ 2 - (w s / s) ^ 2) 0 t := by
      obtain ⟨dv, du⟩ := radial_reduced_deriv hb ht
      refine ((dv.pow 2).sub (du.pow 2)).congr_deriv ?_
      ring
    have hl := (hv.pow 2).sub (hu.pow 2)
    rw [one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero] at hl
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl ?_
    filter_upwards [hz.eventually (eventually_gt_atTop 0)] with x hx
    exact radial_constant hc hr hx

/-- Z pierwszej całki i granicy członu brzegowego w początku wynika `r h(r) → 0`.
Brak dodatkowego założenia regularności profilu w zerze. -/
theorem radial_origin_decay (hb : RadialBPS w h)
    (hi : Tendsto (profileBoundary w h) atTop (𝓝 1))
    (ho : Tendsto (profileBoundary w h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => r * h r) (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ((hx.pow 4).sub ((hx.mul ho).const_mul 2)).sqrt
  norm_num at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  obtain ⟨hp, he⟩ := radial_invariant hb hi hr
  have hpos : 0 ≤ 1 + r * h r := by
    have h₁ := mul_le_mul_of_nonneg_left hp hr.le
    rw [mul_add, mul_one, mul_one_div_cancel hr.ne'] at h₁
    linarith
  have hw : w r ^ 2 = (1 + r * h r) ^ 2 - r ^ 2 := by
    field_simp [hr.ne'] at he
    linarith
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, profileBoundary, hw]
  have h₁ := mul_nonneg hpos (sq_nonneg (r * h r))
  have h₂ := sq_nonneg (r * h r - r ^ 2)
  linarith

/-! ### Usunięcie przesunięcia i wybór znaku -/

/-- Wielkość stała dla dodatniej gałęzi równania Riccatiego. -/
private def shiftConstant (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  exp (2 * r) * ((h r + 1 / r - 1) / (h r + 1 / r + 1))

/-- Zerowa pochodna wyznaczona przez pierwszą całkę. -/
private theorem shiftConstant_deriv (hb : RadialBPS w h)
    (hi : Tendsto (profileBoundary w h) atTop (𝓝 1)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (shiftConstant h) 0 r := by
  obtain ⟨hl, he⟩ := radial_invariant hb hi hr
  have hd : HasDerivAt (fun t => h t + 1 / t) (1 - (h r + 1 / r) ^ 2) r :=
    (radial_reduced_deriv hb hr).1.congr_deriv (by linarith)
  have hn : h r + 1 / r + 1 ≠ 0 := by linarith
  refine ((((hasDerivAt_id' r).const_mul 2).exp).mul
    ((hd.sub_const 1).div (hd.add_const 1) hn)).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp [hn]
  ring

/-- Granica w początku ustala stałą całkowania bez założenia granic osobno dla `w,h`. -/
private theorem shiftConstant_eq (hb : RadialBPS w h)
    (hi : Tendsto (profileBoundary w h) atTop (𝓝 1))
    (ho : Tendsto (profileBoundary w h) (𝓝[>] 0) (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    shiftConstant h r = 1 := by
  have hx : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (radial_origin_decay hb hi ho).add_const 1
  have hs := (hx.const_mul 2).rexp.mul ((ht.sub hx).div (ht.add hx) (by norm_num))
  norm_num at hs
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hs ?_
  filter_upwards [self_mem_nhdsWithin] with t hp
  change 0 < t at hp
  rw [radial_constant (f := shiftConstant h) (fun _ hu => shiftConstant_deriv hb hi hu) hr hp,
    shiftConstant]
  change exp (2 * t) * _ = exp (2 * t) * ((t * h t + 1 - t) / (t * h t + 1 + t))
  have hm : t * (h t + 1 / t - 1) = t * h t + 1 - t := by field_simp [hp.ne']
  have hp' : t * (h t + 1 / t + 1) = t * h t + 1 + t := by field_simp [hp.ne']
  rw [← hm, ← hp', mul_div_mul_left _ _ hp.ne']

/-- Równania i dwa warunki brzegowe iloczynu wyznaczają profil Higgsa jednoznacznie. -/
theorem radial_higgs_unique (hb : RadialBPS w h)
    (hi : Tendsto (profileBoundary w h) atTop (𝓝 1))
    (ho : Tendsto (profileBoundary w h) (𝓝[>] 0) (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    h r = bpsH r := by
  have hb₀ : RadialBPS bpsW bpsH := fun _ hpos => bps_first_order_eqs hpos
  have hi₀ : Tendsto (profileBoundary bpsW bpsH) atTop (𝓝 1) := bpsBoundary_tendsto_one_atTop
  have ho₀ : Tendsto (profileBoundary bpsW bpsH) (𝓝[>] 0) (𝓝 0) := by
    change Tendsto bpsBoundary (𝓝[>] 0) (𝓝 0)
    simpa only [boundary_zero] using
      (boundary_analytic 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have he := (shiftConstant_eq hb hi ho hr).trans (shiftConstant_eq hb₀ hi₀ ho₀ hr).symm
  have hv := (radial_invariant hb hi hr).1
  have hv₀ := (radial_invariant hb₀ hi₀ hr).1
  unfold shiftConstant at he
  rw [mul_right_inj' (Real.exp_pos _).ne',
    div_eq_div_iff (by linarith) (by linarith)] at he
  linarith

/-- Klasyfikacja wszystkich rozwiązań radialnych z podanymi granicami iloczynu.
Znak cechowania jest wspólny dla całej półosi, nawet bez ciągłości w początku. -/
theorem radial_bps_classification (hb : RadialBPS w h)
    (hi : Tendsto (profileBoundary w h) atTop (𝓝 1))
    (ho : Tendsto (profileBoundary w h) (𝓝[>] 0) (𝓝 0)) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ r : ℝ, 0 < r → h r = bpsH r ∧ w r = s * regularW r := by
  have hh (r : ℝ) (hr : 0 < r) := radial_higgs_unique hb hi ho hr
  have hc (r : ℝ) (hr : 0 < r) : HasDerivAt (fun t => w t / bpsW t) 0 r := by
    refine ((hb r hr).1.div (bps_first_order_eqs hr).1 (bpsW_bounds hr).1.ne').congr_deriv ?_
    rw [hh r hr]
    ring
  refine ⟨w 1 / bpsW 1, ?_, ?_⟩
  · have hb₀ : RadialBPS bpsW bpsH := fun _ hpos => bps_first_order_eqs hpos
    have hu := (radial_invariant hb hi zero_lt_one).2
    have hu₀ := (radial_invariant hb₀ bpsBoundary_tendsto_one_atTop zero_lt_one).2
    rw [hh 1 zero_lt_one, div_one] at hu
    simp only [div_one] at hu hu₀
    rw [div_pow, div_eq_iff (pow_ne_zero 2 (bpsW_bounds zero_lt_one).1.ne')]
    linarith
  · intro r hr
    refine ⟨hh r hr, ?_⟩
    rw [regularW_eq hr.ne']
    exact (div_eq_iff (bpsW_bounds hr).1.ne').mp (radial_constant hc hr zero_lt_one)

/-- W dodatnim cechowaniu w początku jedynym rozwiązaniem jest para Prasada–Sommerfielda. -/
theorem radial_bps_unique (hb : RadialBPS w h)
    (hi : Tendsto (profileBoundary w h) atTop (𝓝 1))
    (ho : Tendsto (profileBoundary w h) (𝓝[>] 0) (𝓝 0))
    (hw : Tendsto w (𝓝[>] 0) (𝓝 1)) :
    Set.EqOn w regularW (Set.Ioi 0) ∧ Set.EqOn h bpsH (Set.Ioi 0) := by
  obtain ⟨s, _, hs⟩ := radial_bps_classification hb hi ho
  have hlim : Tendsto regularW (𝓝[>] 0) (𝓝 1) := by
    simpa only [regularW_zero] using (show ContinuousAt regularW 0 from regularW_continuous.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have he : 1 = s * 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq hw (hlim.const_mul s) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hs r hr).2
  rw [mul_one] at he
  subst s
  exact ⟨fun r hr => (hs r hr).2.trans (one_mul _), fun r hr => (hs r hr).1⟩

end SeedCore.L5_BPSTail
end

namespace SeedCore.L5_BPSTail

/-! ## Audyt zależności -/

#print axioms exp_denom_pos
#print axioms bpsW_exp_exact
#print axioms bpsW_exp_strict_lower
#print axioms bpsW_exp_ratio
#print axioms bpsW_exp_best
#print axioms bpsW_exp_upper
#print axioms exp_neg_limit
#print axioms exp_neg_two_limit
#print axioms bpsW_exp_limit
#print axioms bpsW_atTop
#print axioms bpsH_deficit
#print axioms bpsH_lt_one
#print axioms bpsH_deficit_limit
#print axioms bpsH_atTop
#print axioms boundary_tail_identity
#print axioms tail_gt_coulomb
#print axioms tail_coulomb_error
#print axioms tailCoeff
#print axioms tail_factor
#print axioms tailCoeff_limit
#print axioms exterior_second_limit
#print axioms boundary_tail_limit
#print axioms core_tail_limit
#print axioms lowerPoly
#print axioms lowerPoly_pos
#print axioms lowerPoly_mul_sq
#print axioms deficit_poly
#print axioms bpsW_sq_deficit_lower
#print axioms radius_poly
#print axioms correction_lower
#print axioms boundary_tail_le_of_one_le
#print axioms boundary_bounds
#print axioms boundary_tail_le
#print axioms tail_integral_bounds
#print axioms localizationRadius
#print axioms localizationRadius_pos
#print axioms quantitative_localization
#print axioms localization_at_radius
#print axioms correction_strictAnti
#print axioms upper_tail_from_profile
#print axioms refinedRadius
#print axioms refinedRadius_lower
#print axioms refined_localization
#print axioms necessary_radius
#print axioms unique_mass_radius
#print axioms mass_radius_window
#print axioms refined_width_asymptotic
#print axioms refined_width_limit
#print axioms massRadius
#print axioms massRadius_spec
#print axioms massRadius_le_iff
#print axioms massRadius_strictAnti
#print axioms massRadius_inverse_bounds
#print axioms massRadius_error_limit
#print axioms inverse_tail_factor
#print axioms massRadius_asymptotic
#print axioms r_mul_bpsW_atTop
#print axioms volumeDensity_atTop
#print axioms radial_first_moment_diverges
#print axioms RadialBPS
#print axioms profileBoundary
#print axioms boundarySlope
#print axioms radial_boundary_deriv
#print axioms radial_slope_sample
#print axioms sample_estimate
#print axioms radial_vacuum_samples
#print axioms radial_constant
#print axioms radial_reduced_deriv
#print axioms radial_invariant
#print axioms radial_origin_decay
#print axioms shiftConstant
#print axioms shiftConstant_deriv
#print axioms shiftConstant_eq
#print axioms radial_higgs_unique
#print axioms radial_bps_classification
#print axioms radial_bps_unique

end SeedCore.L5_BPSTail
