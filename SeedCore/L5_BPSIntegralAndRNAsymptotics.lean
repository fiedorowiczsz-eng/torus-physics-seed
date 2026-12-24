import SeedCore.L5_UnifiedEYMHPlebanski
import SeedCore.L5_BlochHiggsJackiwRebbi

/-!
# SeedCore.L5_BPSIntegralAndRNAsymptotics — Całkowa granica Bogomolnego i masa BPS = 1, pełne statyczne równania Einsteina (`G^t_t = G^r_r = G^θ_θ = 0 ⇒ A = B ⇒ γ_PPN = 1`), asymptotyka RN+skalar (Raport 81) oraz most do `blochHiggs`

Fala 24 — zamyka punkty §5.5(a)–(c) z `83_RAPORT_FALA23_UNIFIED_EYMH_PLEBANSKI.txt` oraz spina w Lean 4
kluczowe odkrycia analityczne z zakończonego sukcesem Etapu 5B (`81_RAPORT_5B_UNIFIKACJA_EYMH.md`):

1. **Most potencjału Higgsa EYMH/BFM do obiektu Ziarna `blochHiggs` (§5.5a raportu 83):**
   - `blochHiggs_trace_sq_re`: dla dowolnego `u : SeedPair` zachodzi dokładnie
     `(1 / 2) * (Matrix.trace (blochHiggs u * blochHiggs u)).re = (normSq u) ^ 2`.
   - `blochHiggs_higgsPotential_eq_bfm`: dla `normSq u = v * h` potencjał Higgsa zbudowany
     z `blochHiggs u` ma dokładnie postać radialną `(λ / 4) * v ^ 4 * (h ^ 2 - 1) ^ 2` z `bvp5b.py` / `gg.py`.
2. **Całkowa nierówność Bogomolnego (`λ ≥ 0`), ścisła masa BPS = 1 i dodatnia masa grawitująca `μ(R) > 0` (§5.5b):**
   - `bpsW_bounds` i `bpsH_bounds`: dla każdego `r > 0` zachodzi `0 < bpsW r ≤ 1` oraz `0 ≤ bpsH r ≤ r`.
   - `bpsBoundary_tendsto_zero_atZero` i `bpsBoundary_tendsto_one_atTop`: granice członu brzegowego
     `bpsBoundary r := bpsH r * (1 - (bpsW r) ^ 2)` wynoszą dokładnie `0` przy `r → 0⁺` i `1` przy `r → +∞`.
   - `bogomolny_interval_integral_ge`: dla dowolnego profilu `C¹` na `[ε, R]` (`0 < ε ≤ R`) i `λ ≥ 0`:
     `h R * (1 - w R ^ 2) - h ε * (1 - w ε ^ 2) ≤ ∫ r in ε..R, (flatRadialEnergy ... + (λ/4) r² (h² - 1)²)`.
   - `bps_interval_energy_exact` i `bps_total_energy_eq_one`: ścisła całka energii BPS na `[1/R, R]`
     zbiega przy `R → +∞` do `1` (w jednostkach `4π v / g`).
   - `bfmMass_pos_of_pos_point`: jeśli `μ r₁ ≥ 0`, `μ' = bfmMassDeriv ≥ 0` i w pewnym punkcie gęstość jest
     ściśle dodatnia, to `0 < μ r₂` (zamyka uwagę §5.3 raportu 83 o `M_ADM > 0`).
3. **Pełne statyczne próżniowe równania Einsteina w cechowaniu izotropowym — w tym część bezśladowa (§5.5c, §5.2):**
   - `isoGtt`, `isoRtt`, `isoGrr`, `isoGthth`: jawne składowe mieszane tensora Einsteina i Ricciego
     dla metryki `ds² = -α(r)² dt² + ψ(r)⁴ (dr² + r² dΩ²)` (zweryfikowane przez `80_derive_einstein_sympy.py`).
   - `harmonicFamily_trace_zero`: dla CAŁEJ dwuparametrowej rodziny harmonicznej `ψ = 1 + A/r`, `α ψ = 1 - B/r`
     część śladowa (`isoGtt = 0` i `isoRtt = 0`) znika dla DOWOLNYCH `A, B` (z `γ_PPN = 2A/(A+B)`).
   - `harmonicFamily_Grr_and_Gthth`: część bezśladowa daje dokładnie
     `isoGrr = -2 r³ (A - B) / ((A + r)⁵ (r - B))` i `isoGthth = r³ (A - B) / ((A + r)⁵ (r - B))`.
   - `harmonicFamily_full_vacuum_iff`: pełna próżnia (`isoGtt = isoRtt = isoGrr = isoGthth = 0`) zachodzi
     WTEDY I TYLKO WTEDY, gdy `A = B` (czyli `M_ADM = M_Komar`, co wymusza `γ_PPN = 1` i dokładnego Schwarzschilda).
4. **Analityczne wzory asymptotyczne RN + ładunek skalarny `c` z Raportu 81 (Etap 5B §2.1):**
   - `rn_gamma_eff_asymptotic`: `x * (γ_eff(x) - 1) → 3 m / 4 + αG (Q² - c²) / (4 m)` przy `x → +∞`
     (wyjaśnia formalnie kasowanie członu RN w BPS dla `c = Q = 1`).
   - `rn_nopt_asymptotic`: `x * ((n_opt(x) - 1) * x / m - 2) → 7 m / 4 - αG (3 Q² + c²) / (4 m)`.
   - `rn_charge_recovery_exact`: dla `m = αG * M` i `d₁ = 7 m / 4 - αG (3 Q² + c²) / (4 m)` zachodzi
     `(7 m / 4 - d₁) * (4 M / 3) - c² / 3 = Q²` (dokładny wzór `Q_RN` z `81_RAPORT_5B_UNIFIKACJA_EYMH.md`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_BPSIntegralAndRNAsymptotics

open Real Filter MeasureTheory intervalIntegral Matrix
open SeedCore L0_Seed
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_UnifiedEYMHPlebanski

/-! ### 1. Most potencjału Higgsa EYMH/BFM do obiektu Ziarna `blochHiggs` (§5.5a) -/

/-- **Kwadrat normy pola Higgsa `blochHiggs u` z Ziarna `L0`:**
`(1 / 2) * Re Tr((blochHiggs u)²) = (normSq u)²`. -/
theorem blochHiggs_trace_sq_re (u : SeedPair) :
    (1 / 2 : ℝ) * (Matrix.trace (blochHiggs u * blochHiggs u)).re = (normSq u) ^ 2 := by
  rw [blochHiggs_sq u, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  simp [Complex.mul_re]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  ring

/-- **Zgodność potencjału Higgsa z `blochHiggs u` z potencjałem radialnym `bvp5b.py` / `gg.py`:**
gdy `normSq u = v * h`, wielkość `(λ / 4) * ((1/2) Re Tr((blochHiggs u)²) - v²)²`
równa się dokładnie `(λ / 4) * v⁴ * (h² - 1)²`. -/
theorem blochHiggs_higgsPotential_eq_bfm (lam v h : ℝ) {u : SeedPair} (hu : normSq u = v * h) :
    (lam / 4 : ℝ) * ((1 / 2 : ℝ) * (Matrix.trace (blochHiggs u * blochHiggs u)).re - v ^ 2) ^ 2 =
      (lam / 4 : ℝ) * v ^ 4 * (h ^ 2 - 1) ^ 2 := by
  rw [blochHiggs_trace_sq_re u, hu]
  ring

/-! ### 2. Całkowa granica Bogomolnego (`λ ≥ 0`), ścisła masa BPS = 1 i `μ(r₂) > 0` (§5.5b) -/

/-- Funkcja brzegowa Bogomolnego dla analitycznego monopola BPS: `bpsBoundary r = bpsH r * (1 - (bpsW r)²)`. -/
def bpsBoundary (r : ℝ) : ℝ :=
  bpsH r * (1 - (bpsW r) ^ 2)

/-- Oszacowania punktowe funkcji `bpsW r = r / sinh r`: dla każdego `r > 0` zachodzi `0 < bpsW r ≤ 1`. -/
theorem bpsW_bounds {r : ℝ} (hr : 0 < r) : 0 < bpsW r ∧ bpsW r ≤ 1 := by
  have hsh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hge : r ≤ Real.sinh r := by
    have hf : ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh t - 1) t :=
      fun t _ => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    have hcont : ContinuousOn (fun s => Real.sinh s - s) (Set.Icc 0 r) :=
      fun t ht => (hf t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun s => Real.sinh s - s) (interior (Set.Icc 0 r)) :=
      fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hnn : ∀ t ∈ interior (Set.Icc 0 r), 0 ≤ deriv (fun s => Real.sinh s - s) t := fun t ht => by
      rw [(hf t (interior_subset ht)).deriv]
      linarith [Real.one_le_cosh t]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont hdiff hnn
      (Set.left_mem_Icc.mpr hr.le) (Set.right_mem_Icc.mpr hr.le) hr.le
    simp only [Real.sinh_zero, sub_self] at hmono
    linarith
  unfold bpsW
  exact ⟨div_pos hr hsh_pos, (div_le_one hsh_pos).mpr hge⟩

/-- **Oszacowania punktowe funkcji `bpsH r = cosh r / sinh r - 1 / r`:**
dla każdego `r > 0` zachodzi dokładnie `0 ≤ bpsH r ≤ r`. -/
theorem bpsH_bounds {r : ℝ} (hr : 0 < r) : 0 ≤ bpsH r ∧ bpsH r ≤ r := by
  have hsh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hf (t : ℝ) : HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
    have d1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have d2 := d1.sub (Real.hasDerivAt_sinh t)
    refine d2.congr_deriv ?_
    simp only [id_eq]; ring
  have hcont : ContinuousOn (fun s => s * Real.cosh s - Real.sinh s) (Set.Icc 0 r) :=
    fun t _ => (hf t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => s * Real.cosh s - Real.sinh s) (interior (Set.Icc 0 r)) :=
    fun t _ => (hf t).differentiableAt.differentiableWithinAt
  have hlo : 0 ≤ r * Real.cosh r - Real.sinh r := by
    have hnn : ∀ t ∈ interior (Set.Icc 0 r), 0 ≤ deriv (fun s => s * Real.cosh s - Real.sinh s) t := fun t ht => by
      rw [(hf t).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont hdiff hnn
      (Set.left_mem_Icc.mpr hr.le) (Set.right_mem_Icc.mpr hr.le) hr.le
    simpa [Real.sinh_zero] using hmono
  have hhi : r * Real.cosh r - Real.sinh r ≤ r ^ 2 * Real.sinh r := by
    let g : ℝ → ℝ := fun s => (r * Real.sinh r) * s - (s * Real.cosh s - Real.sinh s)
    have hg (t : ℝ) : HasDerivAt g (r * Real.sinh r - t * Real.sinh t) t := by
      have d1 := ((hasDerivAt_id t).const_mul (r * Real.sinh r)).sub (hf t)
      refine d1.congr_deriv ?_; ring
    have hg_cont : ContinuousOn g (Set.Icc 0 r) :=
      fun t _ => (hg t).continuousAt.continuousWithinAt
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 r)) :=
      fun t _ => (hg t).differentiableAt.differentiableWithinAt
    have hg_nn : ∀ t ∈ interior (Set.Icc 0 r), 0 ≤ deriv g t := fun t ht => by
      rw [(hg t).deriv]
      have ht_mem := interior_subset ht
      have hsh_le : Real.sinh t ≤ Real.sinh r := Real.sinh_le_sinh.mpr ht_mem.2
      have hsh_nn : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht_mem.1
      nlinarith [ht_mem.1, ht_mem.2]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hg_cont hg_diff hg_nn
      (Set.left_mem_Icc.mpr hr.le) (Set.right_mem_Icc.mpr hr.le) hr.le
    dsimp only [g] at hmono
    simp only [mul_zero, zero_mul, Real.sinh_zero, sub_self] at hmono
    nlinarith
  have hEq : bpsH r = (r * Real.cosh r - Real.sinh r) / (r * Real.sinh r) := by
    unfold bpsH
    field_simp [hr.ne', hsh_pos.ne']
  rw [hEq]
  have hden : 0 < r * Real.sinh r := mul_pos hr hsh_pos
  refine ⟨div_nonneg hlo hden.le, ?_⟩
  rw [div_le_iff₀ hden]
  nlinarith

/-- Granica `bpsBoundary (1 / R) → 0` przy `R → +∞` (człon brzegowy Bogomolnego w `r → 0⁺`). -/
theorem bpsBoundary_tendsto_zero_atZero :
    Tendsto (fun R : ℝ => bpsBoundary (1 / R)) atTop (nhds 0) := by
  have hinv : Tendsto (fun R : ℝ => (1 : ℝ) / R) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hr : 0 < 1 / R := div_pos one_pos hR
    have hH := (bpsH_bounds hr).1
    have hW := bpsW_bounds hr
    have h1mw : 0 ≤ 1 - (bpsW (1 / R)) ^ 2 := by nlinarith [hW.1, hW.2]
    exact mul_nonneg hH h1mw
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hr : 0 < 1 / R := div_pos one_pos hR
    have hH := bpsH_bounds hr
    have hW := bpsW_bounds hr
    have h1mw_le : 1 - (bpsW (1 / R)) ^ 2 ≤ 1 := by nlinarith [hW.1]
    unfold bpsBoundary
    nlinarith [hH.1, hH.2, h1mw_le]

/-- Granica `bpsBoundary R → 1` przy `R → +∞` (topologiczny ładunek monopola BPS w nieskończoności). -/
theorem bpsBoundary_tendsto_one_atTop :
    Tendsto bpsBoundary atTop (nhds 1) := by
  have hW0 : Tendsto bpsW atTop (nhds 0) := by
    have hexp : Tendsto (fun r : ℝ => 4 * (r * Real.exp (-r))) atTop (nhds 0) := by
      have h1 : Tendsto (fun r : ℝ => r * Real.exp (-r)) atTop (nhds 0) := by
        simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using h1.const_mul (4 : ℝ)
    refine squeeze_zero' ?_ ?_ hexp
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      exact (bpsW_bounds hr).1.le
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with r hr
      have hsh_ge : Real.exp r / 4 ≤ Real.sinh r := by
        rw [Real.sinh_eq]
        have he_ge : (2 : ℝ) ≤ Real.exp r := by
          have h1 : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
          linarith
        have hneg_le : Real.exp (-r) ≤ Real.exp r / 2 := by
          rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have hprod : Real.exp r * (Real.exp r)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero r)
          nlinarith [Real.exp_pos r, inv_pos.mpr (Real.exp_pos r)]
        linarith
      have he4_pos : 0 < Real.exp r / 4 := div_pos (Real.exp_pos r) (by norm_num)
      unfold bpsW
      have hdiv : r / Real.sinh r ≤ r / (Real.exp r / 4) :=
        div_le_div_of_nonneg_left (by linarith) he4_pos hsh_ge
      have heq : r / (Real.exp r / 4) = 4 * (r * Real.exp (-r)) := by
        rw [Real.exp_neg, div_div_eq_mul_div, div_eq_mul_inv]; ring
      linarith
  have hH1 : Tendsto bpsH atTop (nhds 1) := by
    have he2 : Tendsto (fun r : ℝ => Real.exp (-(2 * r))) atTop (nhds 0) := by
      have h1 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      refine h1.congr fun r => by simp only [Function.comp_apply, id_eq, neg_mul]
    have hcoth : Tendsto (fun r : ℝ => Real.cosh r / Real.sinh r) atTop (nhds 1) := by
      have hnum : Tendsto (fun r : ℝ => 1 + Real.exp (-(2 * r))) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add he2
      have hden : Tendsto (fun r : ℝ => 1 - Real.exp (-(2 * r))) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub he2
      rw [add_zero] at hnum; rw [sub_zero] at hden
      have hq : Tendsto (fun r : ℝ => (1 + Real.exp (-(2 * r))) / (1 - Real.exp (-(2 * r)))) atTop (nhds 1) := by
        simpa only [div_one, Pi.div_def] using hnum.div hden one_ne_zero
      refine hq.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
      have he_ne : Real.exp r ≠ 0 := Real.exp_ne_zero r
      rw [Real.cosh_eq, Real.sinh_eq]
      have h2 : Real.exp (-(2 * r)) = Real.exp (-r) / Real.exp r := by
        rw [← Real.exp_sub]; congr 1; ring
      have hlt : Real.exp (-r) < Real.exp r := Real.exp_lt_exp.mpr (by linarith)
      have hden_ne : 1 - Real.exp (-r) / Real.exp r ≠ 0 := by
        have hlt1 : Real.exp (-r) / Real.exp r < 1 := (div_lt_one (Real.exp_pos r)).mpr hlt
        linarith
      have hsh_ne : Real.exp r - Real.exp (-r) ≠ 0 := by linarith
      rw [h2]
      field_simp [he_ne, hden_ne, hsh_ne]
    have hinv : Tendsto (fun r : ℝ => (1 : ℝ) / r) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    unfold bpsH
    simpa only [sub_zero] using hcoth.sub hinv
  unfold bpsBoundary
  have h1mw : Tendsto (fun r : ℝ => 1 - (bpsW r) ^ 2) atTop (nhds (1 - 0 ^ 2)) :=
    tendsto_const_nhds.sub (hW0.pow 2)
  simpa only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_one] using hH1.mul h1mw

/-- **Całkowa nierówność Bogomolnego na dowolnym przedziale `[ε, R]` (`0 < ε ≤ R`, także dla `λ ≥ 0`):**
dla dowolnych funkcji `C¹` `(w, h)` z ciągłymi pochodnymi `(w', h')` na `[ε, R]` energia radialna
z potencjałem `(λ/4) r² (h² - 1)²` jest zawsze `≥ h(R)(1 - w(R)²) - h(ε)(1 - w(ε)²)`. -/
theorem bogomolny_interval_integral_ge {lam ε R : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) (hle : ε ≤ R)
    {w w' h h' : ℝ → ℝ}
    (hw : ∀ r ∈ Set.Icc ε R, HasDerivAt w (w' r) r)
    (hh : ∀ r ∈ Set.Icc ε R, HasDerivAt h (h' r) r)
    (hw' : ContinuousOn w' (Set.Icc ε R))
    (hh' : ContinuousOn h' (Set.Icc ε R)) :
    h R * (1 - (w R) ^ 2) - h ε * (1 - (w ε) ^ 2) ≤
      ∫ r in ε..R, (flatRadialEnergy r (w r) (w' r) (h r) (h' r) +
        (lam / 4 : ℝ) * r ^ 2 * ((h r) ^ 2 - 1) ^ 2) := by
  have hw_cont : ContinuousOn w (Set.Icc ε R) := fun r hr => (hw r hr).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc ε R) := fun r hr => (hh r hr).continuousAt.continuousWithinAt
  have hbd_deriv : ∀ r ∈ Set.Icc ε R,
      HasDerivAt (fun t => h t * (1 - (w t) ^ 2)) (h' r * (1 - (w r) ^ 2) - 2 * h r * w r * w' r) r := by
    intro r hr
    have d1 : HasDerivAt (fun t => 1 - (w t) ^ 2) (-2 * w r * w' r) r := by
      have dsq := (hw r hr).pow 2
      have dsub := (hasDerivAt_const r (1 : ℝ)).sub dsq
      refine dsub.congr_deriv ?_; ring
    have dprod := (hh r hr).mul d1
    refine dprod.congr_deriv ?_; ring
  have hbd_cont : ContinuousOn (fun r => h' r * (1 - (w r) ^ 2) - 2 * h r * w r * w' r) (Set.Icc ε R) :=
    (hh'.mul (continuousOn_const.sub (hw_cont.pow 2))).sub
      (((continuousOn_const.mul hh_cont).mul hw_cont).mul hw')
  have hE_cont : ContinuousOn
      (fun r => flatRadialEnergy r (w r) (w' r) (h r) (h' r) +
        (lam / 4 : ℝ) * r ^ 2 * ((h r) ^ 2 - 1) ^ 2) (Set.Icc ε R) := by
    unfold flatRadialEnergy
    have hr_ne : ∀ r ∈ Set.Icc ε R, 2 * r ^ 2 ≠ 0 := fun r hr =>
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (lt_of_lt_of_le hε hr.1).ne')
    have t1 : ContinuousOn (fun r => (w' r) ^ 2) (Set.Icc ε R) := hw'.pow 2
    have t2 : ContinuousOn (fun r => (1 / 2 : ℝ) * r ^ 2 * (h' r) ^ 2) (Set.Icc ε R) :=
      (continuousOn_const.mul (continuousOn_pow 2)).mul (hh'.pow 2)
    have t3 : ContinuousOn (fun r => ((w r) ^ 2 - 1) ^ 2 / (2 * r ^ 2)) (Set.Icc ε R) :=
      (((hw_cont.pow 2).sub continuousOn_const).pow 2).div (continuousOn_const.mul (continuousOn_pow 2)) hr_ne
    have t4 : ContinuousOn (fun r => (w r) ^ 2 * (h r) ^ 2) (Set.Icc ε R) :=
      (hw_cont.pow 2).mul (hh_cont.pow 2)
    have t5 : ContinuousOn (fun r => (lam / 4 : ℝ) * r ^ 2 * ((h r) ^ 2 - 1) ^ 2) (Set.Icc ε R) :=
      (continuousOn_const.mul (continuousOn_pow 2)).mul (((hh_cont.pow 2).sub continuousOn_const).pow 2)
    exact (((t1.add t2).add t3).add t4).add t5
  have hftc : (∫ r in ε..R, (h' r * (1 - (w r) ^ 2) - 2 * h r * w r * w' r)) =
      h R * (1 - (w R) ^ 2) - h ε * (1 - (w ε) ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (hh_cont.mul (continuousOn_const.sub (hw_cont.pow 2)))
      (fun r hr => hbd_deriv r ⟨hr.1.le, hr.2.le⟩)
      (hbd_cont.intervalIntegrable_of_Icc hle)]
    rfl
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hle
    (hbd_cont.intervalIntegrable_of_Icc hle)
    (hE_cont.intervalIntegrable_of_Icc hle) fun r hr => ?_
  have hrpos : 0 < r := lt_of_lt_of_le hε hr.1
  have hbog := (bogomolny_radial_ge_deriv hrpos.ne' (w r) (w' r) (h r) (h' r)).1
  have hpot : 0 ≤ (lam / 4 : ℝ) * r ^ 2 * ((h r) ^ 2 - 1) ^ 2 := by positivity
  linarith

/-- **Dokładna energia monopola BPS na dowolnym przedziale `[ε, R]` (`0 < ε ≤ R`):**
równa się dokładnie różnicy `bpsBoundary R - bpsBoundary ε`. -/
theorem bps_interval_energy_exact {ε R : ℝ} (hε : 0 < ε) (hle : ε ≤ R) :
    (∫ r in ε..R, flatRadialEnergy r (bpsW r) (-(bpsW r * bpsH r)) (bpsH r) ((1 - (bpsW r) ^ 2) / r ^ 2)) =
      bpsBoundary R - bpsBoundary ε := by
  have hsh_ne : ∀ r ∈ Set.Icc ε R, Real.sinh r ≠ 0 := fun r hr =>
    (Real.sinh_pos_iff.mpr (lt_of_lt_of_le hε hr.1)).ne'
  have hr_ne : ∀ r ∈ Set.Icc ε R, r ≠ 0 := fun r hr => (lt_of_lt_of_le hε hr.1).ne'
  have hW_cont : ContinuousOn bpsW (Set.Icc ε R) :=
    continuousOn_id.div Real.continuous_sinh.continuousOn hsh_ne
  have hH_cont : ContinuousOn bpsH (Set.Icc ε R) :=
    (Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn hsh_ne).sub
      (continuousOn_const.div continuousOn_id hr_ne)
  have hbd_cont : ContinuousOn bpsBoundary (Set.Icc ε R) :=
    hH_cont.mul (continuousOn_const.sub (hW_cont.pow 2))
  have hE_cont : ContinuousOn
      (fun r => flatRadialEnergy r (bpsW r) (-(bpsW r * bpsH r)) (bpsH r) ((1 - (bpsW r) ^ 2) / r ^ 2))
      (Set.Icc ε R) := by
    unfold flatRadialEnergy
    have hwp : ContinuousOn (fun r => -(bpsW r * bpsH r)) (Set.Icc ε R) := (hW_cont.mul hH_cont).neg
    have hhp : ContinuousOn (fun r => (1 - (bpsW r) ^ 2) / r ^ 2) (Set.Icc ε R) :=
      (continuousOn_const.sub (hW_cont.pow 2)).div (continuousOn_pow 2) fun r hr => pow_ne_zero 2 (hr_ne r hr)
    have t1 := hwp.pow 2
    have t2 : ContinuousOn (fun r => (1 / 2 : ℝ) * r ^ 2 * ((1 - (bpsW r) ^ 2) / r ^ 2) ^ 2) (Set.Icc ε R) :=
      (continuousOn_const.mul (continuousOn_pow 2)).mul (hhp.pow 2)
    have t3 : ContinuousOn (fun r => ((bpsW r) ^ 2 - 1) ^ 2 / (2 * r ^ 2)) (Set.Icc ε R) :=
      (((hW_cont.pow 2).sub continuousOn_const).pow 2).div
      (continuousOn_const.mul (continuousOn_pow 2)) fun r hr => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr_ne r hr))
    have t4 := (hW_cont.pow 2).mul (hH_cont.pow 2)
    exact ((t1.add t2).add t3).add t4
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hbd_cont
    (fun r hr => bps_saturates_bogomolny (lt_of_lt_of_le hε hr.1.le))
    (hE_cont.intervalIntegrable_of_Icc hle)

/-- **Ścisła całkowita masa monopola BPS równa `1` (w jednostkach `4π v / g`, §5.5b raportu 83):**
`∫ r in (1/R)..R, flatRadialEnergy_BPS r → 1` przy `R → +∞`. -/
theorem bps_total_energy_eq_one :
    Tendsto (fun R : ℝ =>
      ∫ r in (1 / R)..R,
        flatRadialEnergy r (bpsW r) (-(bpsW r * bpsH r)) (bpsH r) ((1 - (bpsW r) ^ 2) / r ^ 2))
      atTop (nhds 1) := by
  have hsub : Tendsto (fun R : ℝ => bpsBoundary R - bpsBoundary (1 / R)) atTop (nhds 1) := by
    simpa only [sub_zero] using bpsBoundary_tendsto_one_atTop.sub bpsBoundary_tendsto_zero_atZero
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  have hε : 0 < 1 / R := div_pos one_pos (by linarith)
  have hle : 1 / R ≤ R := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  exact (bps_interval_energy_exact hε hle).symm

/-- **Ścisła dodatniość masy grawitującej monopola EYMH (`0 < μ r₂`, §5.3 raportu 83):**
jeśli `0 ≤ μ r₁`, `μ' = bfmMassDeriv ≥ 0` na `[r₁, r₂]` i w punkcie wewnętrznym `r₀ ∈ (r₁, r₂)`
prawa strona `bfmMassDeriv` jest ściśle dodatnia, to `0 < μ r₂`. -/
theorem bfmMass_pos_of_pos_point {αG lam r₁ r₂ r₀ : ℝ}
    (hα : 0 ≤ αG) (hlam : 0 ≤ lam) (hr₀ : r₀ ∈ Set.Ioo r₁ r₂)
    {μ N w wp h hp : ℝ → ℝ}
    (hN : ∀ r ∈ Set.Icc r₁ r₂, 0 ≤ N r)
    (hDeriv : ∀ r ∈ Set.Icc r₁ r₂,
      HasDerivAt μ (bfmMassDeriv αG lam r (N r) (w r) (wp r) (h r) (hp r)) r)
    (hμ₁ : 0 ≤ μ r₁)
    (hPos0 : 0 < bfmMassDeriv αG lam r₀ (N r₀) (w r₀) (wp r₀) (h r₀) (hp r₀)) :
    0 < μ r₂ := by
  have hle : r₁ ≤ r₂ := le_trans hr₀.1.le hr₀.2.le
  have hμ_ge : μ r₁ ≤ μ r₂ := bfmMass_monotone hα hlam hle hN hDeriv
  by_contra hnot
  have hμ₂_le : μ r₂ ≤ 0 := le_of_not_gt hnot
  have hμ_const : ∀ r ∈ Set.Icc r₁ r₂, μ r = 0 := fun r hr => by
    have h1 : μ r₁ ≤ μ r := bfmMass_monotone hα hlam hr.1
      (fun s hs => hN s ⟨hs.1, le_trans hs.2 hr.2⟩)
      (fun s hs => hDeriv s ⟨hs.1, le_trans hs.2 hr.2⟩)
    have h2 : μ r ≤ μ r₂ := bfmMass_monotone hα hlam hr.2
      (fun s hs => hN s ⟨le_trans hr.1 hs.1, hs.2⟩)
      (fun s hs => hDeriv s ⟨le_trans hr.1 hs.1, hs.2⟩)
    linarith
  have hEqOn : Set.EqOn μ (fun _ => (0 : ℝ)) (Set.Ioo r₁ r₂) :=
    fun r hr => hμ_const r ⟨hr.1.le, hr.2.le⟩
  have hd0 : HasDerivAt μ 0 r₀ := by
    have h0 := hasDerivAt_const r₀ (0 : ℝ)
    exact h0.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr₀) hEqOn)
  have hEqDeriv := (hDeriv r₀ ⟨hr₀.1.le, hr₀.2.le⟩).unique hd0
  linarith

/-! ### 3. Pełne statyczne próżniowe równania Einsteina w cechowaniu izotropowym — część śladowa i bezśladowa (§5.5c, §5.2) -/

/-- Składowa `G^t_t` tensora Einsteina w statycznej metryce izotropowej `ds² = -α² dt² + ψ⁴ (dr² + r² dΩ²)`:
więź hamiltonowska (`= 4 Δψ / ψ⁵`). -/
def isoGtt (r ψ ψ' ψ'' : ℝ) : ℝ :=
  4 * (r * ψ'' + 2 * ψ') / (r * ψ ^ 5)

/-- Składowa `R^t_t` tensora Ricciego w statycznej metryce izotropowej (równanie lapsu). -/
def isoRtt (r α α' α'' ψ ψ' : ℝ) : ℝ :=
  -(r * ψ * α'' + 2 * r * α' * ψ' + 2 * ψ * α') / (r * α * ψ ^ 5)

/-- Składowa radialna `G^r_r` tensora Einsteina (część bezśladowa — poza więzem śladowym!). -/
def isoGrr (r α α' ψ ψ' : ℝ) : ℝ :=
  2 * (2 * r * α * ψ' ^ 2 + 2 * r * ψ * α' * ψ' + 2 * α * ψ * ψ' + ψ ^ 2 * α') / (r * α * ψ ^ 6)

/-- Składowa kątowa `G^θ_θ = G^φ_φ` tensora Einsteina (część bezśladowa). -/
def isoGthth (r α α' α'' ψ ψ' ψ'' : ℝ) : ℝ :=
  (2 * r * α * ψ * ψ'' - 2 * r * α * ψ' ^ 2 + r * ψ ^ 2 * α'' + 2 * α * ψ * ψ' + ψ ^ 2 * α') /
    (r * α * ψ ^ 6)

/-- Dwuparametrowa rodzina radialnych funkcji harmonicznych `ψ = 1 + A/r`, `α ψ = 1 - B/r` (`γ_PPN = 2A/(A+B)`). -/
def harmPsi (A r : ℝ) : ℝ := 1 + A / r
def harmAlpha (A B r : ℝ) : ℝ := (1 - B / r) / (1 + A / r)

/-- **Część śladowa (`G^t_t = 0` i `R^t_t = 0`) znika dla CAŁEJ dwuparametrowej rodziny harmonicznej `(A, B)`:**
formalizuje sprostowanie §5.2 raportu 83 — sama harmoniczność `Δψ = 0, Δ(αψ) = 0` jest warunkiem
koniecznym, ale NIE dostatecznym próżni Einsteina (dopuszcza dowolne `A ≠ B`, czyli `γ_PPN ≠ 1`). -/
theorem harmonicFamily_trace_zero (A B r : ℝ)
    (hr : r ≠ 0) (hp : A + r ≠ 0) :
    let ψ := harmPsi A r
    let ψ' := -A / r ^ 2
    let ψ'' := 2 * A / r ^ 3
    let α := harmAlpha A B r
    let α' := (A + B) / (A + r) ^ 2
    let α'' := -2 * (A + B) / (A + r) ^ 3
    isoGtt r ψ ψ' ψ'' = 0 ∧ isoRtt r α α' α'' ψ ψ' = 0 := by
  intro ψ ψ' ψ'' α α' α''
  dsimp only [ψ, ψ', ψ'', α, α', α'']
  unfold isoGtt isoRtt harmPsi harmAlpha
  refine ⟨?_, ?_⟩
  · have hnum : r * (2 * A / r ^ 3) + 2 * (-A / r ^ 2) = 0 := by field_simp [hr]; ring
    rw [hnum, mul_zero, zero_div]
  · have hnum :
        r * (1 + A / r) * (-2 * (A + B) / (A + r) ^ 3) +
        2 * r * ((A + B) / (A + r) ^ 2) * (-A / r ^ 2) +
        2 * (1 + A / r) * ((A + B) / (A + r) ^ 2) = 0 := by
      field_simp [hr, hp]
      ring
    rw [hnum, neg_zero, zero_div]

/-- **Część bezśladowa (`G^r_r` i `G^θ_θ`) dla dwuparametrowej rodziny harmonicznej `(A, B)`:**
`isoGrr = -2 r³ (A - B) / ((A + r)⁵ (r - B))` oraz `isoGthth = r³ (A - B) / ((A + r)⁵ (r - B))`. -/
theorem harmonicFamily_Grr_and_Gthth (A B r : ℝ)
    (hr : r ≠ 0) (hp : A + r ≠ 0) (hm : r - B ≠ 0) :
    let ψ := harmPsi A r
    let ψ' := -A / r ^ 2
    let ψ'' := 2 * A / r ^ 3
    let α := harmAlpha A B r
    let α' := (A + B) / (A + r) ^ 2
    let α'' := -2 * (A + B) / (A + r) ^ 3
    isoGrr r α α' ψ ψ' = -2 * r ^ 3 * (A - B) / ((A + r) ^ 5 * (r - B)) ∧
    isoGthth r α α' α'' ψ ψ' ψ'' = r ^ 3 * (A - B) / ((A + r) ^ 5 * (r - B)) := by
  intro ψ ψ' ψ'' α α' α''
  dsimp only [ψ, ψ', ψ'', α, α', α'']
  unfold isoGrr isoGthth harmPsi harmAlpha
  have h1p : 1 + A / r = (A + r) / r := by field_simp [hr]; ring
  have h1m : 1 - B / r = (r - B) / r := by field_simp [hr]
  rw [h1p, h1m]
  refine ⟨?_, ?_⟩
  · field_simp [hr, hp, hm]
    ring
  · field_simp [hr, hp, hm]
    ring

/-- **Pełna próżnia Einsteina (`G^t_t = R^t_t = G^r_r = G^θ_θ = 0`) wymusza `A = B` (czyli izotropowego Schwarzschilda i `γ_PPN = 1`):**
zamyka wprost punkt §5.5(c) i §5.2 raportu 83 — w rodzinie radialnych funkcji harmonicznych warunek
bezśladowy jednoznacznie wybiera `A = B = M / 2`. -/
theorem harmonicFamily_full_vacuum_iff (A B r : ℝ)
    (hr : r ≠ 0) (hp : A + r ≠ 0) (hm : r - B ≠ 0) :
    let ψ := harmPsi A r
    let ψ' := -A / r ^ 2
    let ψ'' := 2 * A / r ^ 3
    let α := harmAlpha A B r
    let α' := (A + B) / (A + r) ^ 2
    let α'' := -2 * (A + B) / (A + r) ^ 3
    (isoGtt r ψ ψ' ψ'' = 0 ∧ isoRtt r α α' α'' ψ ψ' = 0 ∧
     isoGrr r α α' ψ ψ' = 0 ∧ isoGthth r α α' α'' ψ ψ' ψ'' = 0) ↔ A = B := by
  intro ψ ψ' ψ'' α α' α''
  obtain ⟨hGtt, hRtt⟩ := harmonicFamily_trace_zero A B r hr hp
  obtain ⟨hGrr, hGthth⟩ := harmonicFamily_Grr_and_Gthth A B r hr hp hm
  have hden : (A + r) ^ 5 * (r - B) ≠ 0 := mul_ne_zero (pow_ne_zero 5 hp) hm
  constructor
  · rintro ⟨_, _, hrr, _⟩
    rw [hGrr, div_eq_zero_iff] at hrr
    have hnum : -2 * r ^ 3 * (A - B) = 0 := hrr.resolve_right hden
    have hc : -2 * r ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hr)
    have hsub : A - B = 0 := (mul_eq_zero.mp hnum).resolve_left hc
    linarith
  · rintro rfl
    refine ⟨hGtt, hRtt, ?_, ?_⟩
    · rw [hGrr]; simp
    · rw [hGthth]; simp

/-! ### 4. Analityczna asymptotyka RN + ładunek skalarny `c` z Raportu 81 (Etap 5B §2.1) -/

/-- Asymptotyczny czynnik konforemny Reissnera–Nordströma z ładunkiem magnetycznym `Q` i skalarnym `c`:
`ψ_RN(x) = 1 + m / (2 x) - αG (Q² + c²) / (8 x²)`. -/
def rnPsi (m αG Q c x : ℝ) : ℝ :=
  1 + m / (2 * x) - αG * (Q ^ 2 + c ^ 2) / (8 * x ^ 2)

/-- Asymptotyczne `χ_RN = α ψ` Reissnera–Nordströma z ładunkiem magnetycznym `Q` i skalarnym `c`:
`χ_RN(x) = 1 - m / (2 x) + αG (3 Q² - c²) / (8 x²)`. -/
def rnChi (m αG Q c x : ℝ) : ℝ :=
  1 - m / (2 * x) + αG * (3 * Q ^ 2 - c ^ 2) / (8 * x ^ 2)

private lemma tendsto_const_div_pow_zero (a : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun x : ℝ => a / x ^ k) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)

/-- **Asymptotyka `γ_eff` z Raportu 81 (§2.1):**
`x * ((ψ_RN² - 1) / (1 - χ_RN / ψ_RN) - 1) → 3 m / 4 + αG (Q² - c²) / (4 m)` przy `x → +∞`.
Dla monopola BPS (`Q = c = 1`) człon magnetyczny RN w `γ_eff` dokładnie się znosi! -/
theorem rn_gamma_eff_asymptotic {m : ℝ} (hm : m ≠ 0) (αG Q c : ℝ) :
    Tendsto (fun x : ℝ =>
      x * (((rnPsi m αG Q c x) ^ 2 - 1) / (1 - rnChi m αG Q c x / rnPsi m αG Q c x) - 1))
      atTop (nhds (3 * m / 4 + αG * (Q ^ 2 - c ^ 2) / (4 * m))) := by
  let S : ℝ := Q ^ 2 + c ^ 2
  let num : ℝ → ℝ := fun x =>
    (3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4 +
    ((m ^ 3 - 3 * m * αG * S) / 8) / x ^ 1 +
    ((3 * αG ^ 2 * S ^ 2 - 6 * m ^ 2 * αG * S) / 64) / x ^ 2 +
    ((3 * m * αG ^ 2 * S ^ 2) / 128) / x ^ 3 -
    ((αG ^ 3 * S ^ 3) / 512) / x ^ 4
  let den : ℝ → ℝ := fun x => m - (αG * Q ^ 2 / 2) / x ^ 1
  have hnum_t : Tendsto num atTop (nhds ((3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4)) := by
    have h1 : Tendsto (fun x : ℝ =>
        (3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4 +
        ((m ^ 3 - 3 * m * αG * S) / 8) / x ^ 1 +
        ((3 * αG ^ 2 * S ^ 2 - 6 * m ^ 2 * αG * S) / 64) / x ^ 2 +
        ((3 * m * αG ^ 2 * S ^ 2) / 128) / x ^ 3 -
        ((αG ^ 3 * S ^ 3) / 512) / x ^ 4) atTop
        (nhds ((3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4 + 0 + 0 + 0 - 0)) :=
      ((((tendsto_const_nhds.add (tendsto_const_div_pow_zero _ (by norm_num : (1 : ℕ) ≠ 0))).add
      (tendsto_const_div_pow_zero _ (by norm_num : (2 : ℕ) ≠ 0))).add
      (tendsto_const_div_pow_zero _ (by norm_num : (3 : ℕ) ≠ 0))).sub
      (tendsto_const_div_pow_zero _ (by norm_num : (4 : ℕ) ≠ 0)))
    simpa only [add_zero, sub_zero] using h1
  have hden_t : Tendsto den atTop (nhds m) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_pow_zero _ (by norm_num : (1 : ℕ) ≠ 0))
  have hq : Tendsto (fun x : ℝ => num x / den x) atTop (nhds (3 * m / 4 + αG * (Q ^ 2 - c ^ 2) / (4 * m))) := by
    have hlim : ((3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4) / m = 3 * m / 4 + αG * (Q ^ 2 - c ^ 2) / (4 * m) := by
      field_simp [hm]
    rw [← hlim]
    exact hnum_t.div hden_t hm
  have hpsi_t : Tendsto (rnPsi m αG Q c) atTop (nhds 1) := by
    have t1 : Tendsto (fun x : ℝ => (m / 2) / x ^ 1) atTop (nhds 0) :=
      tendsto_const_div_pow_zero _ (by norm_num)
    have t2 : Tendsto (fun x : ℝ => (αG * S / 8) / x ^ 2) atTop (nhds 0) :=
      tendsto_const_div_pow_zero _ (by norm_num)
    have h1 : Tendsto (fun x : ℝ => 1 + (m / 2) / x ^ 1 - (αG * S / 8) / x ^ 2) atTop (nhds 1) := by
      simpa only [add_zero, sub_zero] using (tendsto_const_nhds.add t1).sub t2
    refine h1.congr fun x => by
      unfold rnPsi; dsimp only [S]; rw [pow_one, div_div, div_div]
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
                  hpsi_t.eventually_ne one_ne_zero,
                  hden_t.eventually_ne hm] with x hx hpsi_ne hden_ne
  have hdiff_eq : rnPsi m αG Q c x - rnChi m αG Q c x = den x / x := by
    unfold rnPsi rnChi; dsimp only [den]
    field_simp [hx.ne']
    ring
  have h1m : 1 - rnChi m αG Q c x / rnPsi m αG Q c x = (den x / x) / rnPsi m αG Q c x := by
    rw [← hdiff_eq, sub_div, div_self hpsi_ne]
  have hnum_eq :
      x ^ 2 * ((rnPsi m αG Q c x ^ 2 - 1) * rnPsi m αG Q c x - (rnPsi m αG Q c x - rnChi m αG Q c x)) =
        num x := by
    unfold rnPsi rnChi; dsimp only [num, S]
    field_simp [hx.ne']
    ring
  rw [h1m]
  have hdx_ne : den x / x ≠ 0 := div_ne_zero hden_ne hx.ne'
  have hclean :
      x * ((rnPsi m αG Q c x ^ 2 - 1) / ((den x / x) / rnPsi m αG Q c x) - 1) =
        (x ^ 2 * ((rnPsi m αG Q c x ^ 2 - 1) * rnPsi m αG Q c x - den x / x)) / den x := by
    field_simp [hx.ne', hpsi_ne, hden_ne, hdx_ne]
  rw [hclean, ← hdiff_eq, hnum_eq]

/-- **Asymptotyka współczynnika załamania `D(x) = (n_opt - 1) x / m` z Raportu 81 (§2.1):**
`x * ((ψ_RN³ / χ_RN - 1) * x / m - 2) → 7 m / 4 - αG (3 Q² + c²) / (4 m)` przy `x → +∞`. -/
theorem rn_nopt_asymptotic {m : ℝ} (hm : m ≠ 0) (αG Q c : ℝ) :
    Tendsto (fun x : ℝ =>
      x * (((rnPsi m αG Q c x) ^ 3 / rnChi m αG Q c x - 1) * x / m - 2))
      atTop (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
  let S : ℝ := Q ^ 2 + c ^ 2
  let num : ℝ → ℝ := fun x =>
    (7 * m ^ 2 - αG * (3 * Q ^ 2 + c ^ 2)) / (4 * m) +
    ((m ^ 2 - αG * (9 * Q ^ 2 + c ^ 2)) / 8) / x ^ 1 +
    ((3 * αG ^ 2 * S ^ 2 - 6 * m ^ 2 * αG * S) / (64 * m)) / x ^ 2 +
    ((3 * αG ^ 2 * S ^ 2) / 128) / x ^ 3 -
    ((αG ^ 3 * S ^ 3) / (512 * m)) / x ^ 4
  have hchi_t : Tendsto (rnChi m αG Q c) atTop (nhds 1) := by
    have t1 : Tendsto (fun x : ℝ => (m / 2) / x ^ 1) atTop (nhds 0) :=
      tendsto_const_div_pow_zero _ (by norm_num)
    have t2 : Tendsto (fun x : ℝ => (αG * (3 * Q ^ 2 - c ^ 2) / 8) / x ^ 2) atTop (nhds 0) :=
      tendsto_const_div_pow_zero _ (by norm_num)
    have h1 : Tendsto (fun x : ℝ => 1 - (m / 2) / x ^ 1 + (αG * (3 * Q ^ 2 - c ^ 2) / 8) / x ^ 2) atTop (nhds 1) := by
      simpa only [sub_zero, add_zero] using (tendsto_const_nhds.sub t1).add t2
    refine h1.congr fun x => by
      unfold rnChi; rw [pow_one, div_div, div_div]
  have hnum_t : Tendsto num atTop (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
    have h0 : (7 * m ^ 2 - αG * (3 * Q ^ 2 + c ^ 2)) / (4 * m) =
        7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m) := by field_simp [hm]
    have h1 : Tendsto num atTop
        (nhds ((7 * m ^ 2 - αG * (3 * Q ^ 2 + c ^ 2)) / (4 * m) + 0 + 0 + 0 - 0)) :=
      ((((tendsto_const_nhds.add (tendsto_const_div_pow_zero _ (by norm_num : (1 : ℕ) ≠ 0))).add
      (tendsto_const_div_pow_zero _ (by norm_num : (2 : ℕ) ≠ 0))).add
      (tendsto_const_div_pow_zero _ (by norm_num : (3 : ℕ) ≠ 0))).sub
      (tendsto_const_div_pow_zero _ (by norm_num : (4 : ℕ) ≠ 0)))
    simpa only [h0, add_zero, sub_zero] using h1
  have hq : Tendsto (fun x : ℝ => num x / rnChi m αG Q c x) atTop
      (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
    simpa only [div_one, Pi.div_def] using hnum_t.div hchi_t one_ne_zero
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hchi_t.eventually_ne one_ne_zero] with x hx hchi_ne
  have hclean :
      x * (((rnPsi m αG Q c x) ^ 3 / rnChi m αG Q c x - 1) * x / m - 2) =
        (x * (((rnPsi m αG Q c x) ^ 3 - rnChi m αG Q c x) * x / m - 2 * rnChi m αG Q c x)) /
          rnChi m αG Q c x := by
    field_simp [hx.ne', hm, hchi_ne]
  have hnum_eq :
      x * (((rnPsi m αG Q c x) ^ 3 - rnChi m αG Q c x) * x / m - 2 * rnChi m αG Q c x) = num x := by
    unfold rnPsi rnChi; dsimp only [num, S]
    field_simp [hx.ne', hm]
    ring
  rw [hclean, hnum_eq]

/-- **Dokładne odtworzenie ładunku magnetycznego `Q_RN²` z samej metryki (Raport 81 §2.1):**
dla `m = αG * M` i współczynnika `d₁ = 7 m / 4 - αG (3 Q² + c²) / (4 m)` zachodzi ściśle
`(7 m / 4 - d₁) * (4 M / 3) - c² / 3 = Q²`. -/
theorem rn_charge_recovery_exact {αG M : ℝ} (hα : αG ≠ 0) (hM : M ≠ 0) (Q c : ℝ) :
    let m : ℝ := αG * M
    let d₁ : ℝ := 7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m)
    (7 * m / 4 - d₁) * (4 * M / 3) - c ^ 2 / 3 = Q ^ 2 := by
  intro m d₁
  dsimp only [d₁, m]
  field_simp [hα, hM]
  ring

#print axioms blochHiggs_trace_sq_re
#print axioms blochHiggs_higgsPotential_eq_bfm
#print axioms bpsW_bounds
#print axioms bpsH_bounds
#print axioms bpsBoundary_tendsto_zero_atZero
#print axioms bpsBoundary_tendsto_one_atTop
#print axioms bogomolny_interval_integral_ge
#print axioms bps_interval_energy_exact
#print axioms bps_total_energy_eq_one
#print axioms bfmMass_pos_of_pos_point
#print axioms harmonicFamily_trace_zero
#print axioms harmonicFamily_Grr_and_Gthth
#print axioms harmonicFamily_full_vacuum_iff
#print axioms rn_gamma_eff_asymptotic
#print axioms rn_nopt_asymptotic
#print axioms rn_charge_recovery_exact

end SeedCore.L5_BPSIntegralAndRNAsymptotics
