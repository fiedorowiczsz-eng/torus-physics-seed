import SeedCore.V5.Green.B8GreenSeries

/-! # B8.1. Ustalone analityczne źródło z aliasingiem do modu zerowego

Szereg ∑_{j≥1} 2⁻ʲ cos(2πj y₁) ma średnią ciągłą zero. Ładunek
próbkowany jest dodatni na każdej siatce, choć maleje wykładniczo.
Bez centrowania L5 zwraca za każdym razem pole zerowe.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.L3_LatticeHodge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open MeasureTheory UnitAddTorus Filter Topology
open scoped ContDiff

local instance measure_B8GreenAlias : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8GreenAlias : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def harmonicIndex (n : ℕ) := axial (n + 1)
def dyadicAmp (n : ℕ) : ℂ := Complex.ofReal ((1 / 2 : ℝ) ^ (n + 1))
def fixedSignal : ThreeTorus → ℝ := seriesSource harmonicIndex dyadicAmp

theorem dyadic_norm (n : ℕ) : ‖dyadicAmp n‖ = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [dyadicAmp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem dyadic_norm_sum : HasSum (fun n => ‖dyadicAmp n‖) 1 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hasSum_nat_add_iff' 1] at h
  simp_rw [dyadic_norm]
  norm_num at h
  exact h

theorem dyadic_moment_sum :
    HasSum (fun n => eigen (harmonicIndex n) * ‖dyadicAmp n‖) (24 * Real.pi ^ 2) := by
  have h := hasSum_sq_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  rw [← hasSum_nat_add_iff' 1] at h
  norm_num at h
  convert h.mul_left (4 * Real.pi ^ 2) using 1
  · funext i
    rw [harmonicIndex, axial_eigen, dyadic_norm]
    push_cast
    ring
  · ring

theorem axial_power (n : ℕ) (t : ThreeTorus) :
    mFourier (axial n) t = mFourier (axial 1) t ^ n := by
  induction n with
  | zero =>
    have h : axial 0 = 0 := by funext a; fin_cases a <;> simp [axial]
    rw [h, mFourier_zero, ContinuousMap.one_apply, pow_zero]
  | succ n ih =>
    have h : axial (n + 1) = axial n + axial 1 := by
      funext a
      fin_cases a <;> simp [axial]
    rw [h, mFourier_add, ih, pow_succ]

def ratio (t : ThreeTorus) := Complex.ofReal (1 / 2) * mFourier (axial 1) t

theorem ratio_norm (t : ThreeTorus) : ‖ratio t‖ = 1 / 2 := by
  obtain ⟨y, rfl⟩ := project_open.surjective t
  rw [ratio, mFourier_project, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num)]

theorem fixedSignal_closed (t : ThreeTorus) :
    fixedSignal t = (ratio t * (1 - ratio t)⁻¹).re := by
  have hn : ‖ratio t‖ < 1 := by rw [ratio_norm]; norm_num
  have h := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hn).mul_left (ratio t))
  have hs := series_hasSum harmonicIndex dyadicAmp dyadic_norm_sum.summable t
  apply hs.unique
  refine h.congr_fun fun n => ?_
  rw [← pow_succ', ratio, mul_pow, dyadicAmp, harmonicIndex, axial_power, Complex.ofReal_pow]

theorem fixedSignal_analytic : ContDiff ℝ ω (torusLift fixedSignal) := by
  let z (x : Coord) := ratio (project x)
  have hz : ContDiff ℝ ω z := by
    simp only [z, ratio, mFourier_project]
    exact contDiff_const.mul (phase_analytic _)
  have hn (x) : 1 - z x ≠ 0 := by
    intro he
    have h := ratio_norm (project x)
    change ‖z x‖ = 1 / 2 at h
    rw [← sub_eq_zero.mp he, norm_one] at h
    norm_num at h
  have he : torusLift fixedSignal = fun x => (z x * (1 - z x)⁻¹).re :=
    funext fun _ => fixedSignal_closed _
  have hm : ContDiff ℝ ω (fun x => 1 - z x) := contDiff_const.sub hz
  rw [he]
  exact Complex.reCLM.contDiff.comp (hz.mul (hm.inv hn))

theorem fixedSignal_mean : mean (torusLift fixedSignal) = 0 := by
  have h := series_integral harmonicIndex dyadicAmp dyadic_norm_sum.summable
    (fun _ => 1) (integrable_const _) id continuous_id
  have hz (n : ℕ) :
      (∫ t, (dyadicAmp n * mFourier (harmonicIndex n) t).re ∂torusMeasure) = 0 := by
    rw [torus_integral]
    simp only [mFourier_project]
    exact (tone_mean _ _).trans (ite_eq_right (axial_ne (Nat.succ_pos n)))
  simp only [one_mul, id_eq, hz] at h
  unfold mean torusLift
  rw [← torus_integral fixedSignal]
  exact h.unique hasSum_zero

def chargeTerm (N n : ℕ) : ℝ :=
  if residue N (harmonicIndex n) = 0 then (1 / 2 : ℝ) ^ (n + 1) else 0

def sampledMean (N : ℕ) : ℝ :=
  (∑ x, sampleField N fixedSignal x) / Fintype.card (Grid N)

theorem charge_series (N : ℕ) : HasSum (chargeTerm N) (sampledMean N) := by
  have hc : (Fintype.card (Grid N) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := (hasSum_sum (s := Finset.univ) fun x _ =>
    series_grid_hasSum N harmonicIndex dyadicAmp dyadic_norm_sum.summable x).div_const
      (Fintype.card (Grid N) : ℝ)
  refine h.congr_fun fun n => ?_
  rw [tone_grid_sum, mul_div_cancel_left₀ _ hc, dyadicAmp, Complex.ofReal_re, chargeTerm]

theorem harmonic_dc_iff (N n : ℕ) :
    residue N (harmonicIndex n) = 0 ↔ N + 1 ∣ n + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    simpa [residue, modeOf, harmonicIndex, axial, cube] using congrFun h 0
  · intro h
    funext a
    fin_cases a
    · simpa [residue, modeOf, harmonicIndex, axial, cube] using h
    · simp [residue, modeOf, harmonicIndex, axial]
    · simp [residue, modeOf, harmonicIndex, axial]

/-- Po złożeniu indeksów modulo M pozostają dokładnie wielokrotności M.
Ich suma jest geometryczna o ilorazie 2⁻ᴹ. -/
theorem sampledMean_exact (N : ℕ) :
    sampledMean N = (1 / 2 : ℝ) ^ (N + 1) / (1 - (1 / 2 : ℝ) ^ (N + 1)) := by
  let j (n : ℕ) := (N + 1) * n + N
  have he (n : ℕ) : j n + 1 = (N + 1) * (n + 1) := by unfold j; ring
  have hi : Function.Injective j := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos N) (Nat.add_right_cancel hab)
  have hz (n : ℕ) (hn : n ∉ Set.range j) : chargeTerm N n = 0 := by
    have hu : ¬ N + 1 ∣ n + 1 := by
      rintro ⟨d, hd⟩
      cases d with
      | zero => simp at hd
      | succ d => exact hn ⟨d, Nat.succ.inj ((he d).trans hd.symm)⟩
    rw [chargeTerm, ite_eq_right (mt (harmonic_dc_iff N n).mp hu)]
  have hs := (hi.hasSum_iff hz).mpr (charge_series N)
  let q := (1 / 2 : ℝ) ^ (N + 1)
  have hq : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero N)
  have ht := (hasSum_geometric_of_lt_one (show 0 ≤ q by unfold q; positivity) hq).mul_right q
  apply hs.unique
  rw [div_eq_mul_inv, mul_comm]
  refine ht.congr_fun fun n => ?_
  have hd : N + 1 ∣ j n + 1 := ⟨n + 1, he n⟩
  rw [Function.comp_apply, chargeTerm, ite_eq_left ((harmonic_dc_iff N _).mpr hd),
    he, pow_mul, pow_succ]

theorem sampledMean_bounds (N : ℕ) :
    (1 / 2 : ℝ) ^ (N + 1) ≤ sampledMean N ∧ sampledMean N ≤ (1 / 2 : ℝ) ^ N := by
  have h : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hd : 0 < 1 - (1 / 2 : ℝ) ^ (N + 1) := by linarith
  rw [sampledMean_exact, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor
  · nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (N + 1))]
  · rw [pow_succ] at h ⊢
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (1 / 2 : ℝ) ^ N by positivity)]

theorem fixedSignal_raw (N : ℕ) : lapGreen (sampleField N fixedSignal) = 0 := by
  apply green_off_domain
  intro he
  have h := (sampledMean_bounds N).1
  rw [sampledMean, he, zero_div] at h
  exact (by positivity : 0 < (1 / 2 : ℝ) ^ (N + 1)).not_ge h

theorem fixedSignal_potential :
    1 / (8 * Real.pi ^ 2) ≤ periodicPotential fixedSignal 0 := by
  have h := potential_hasSum harmonicIndex dyadicAmp dyadic_norm_sum.summable 0
  have hh (n : ℕ) : 0 ≤ freeCoeff (harmonicIndex n) * tone (harmonicIndex n) (dyadicAmp n) 0 :=
    mul_nonneg (freeCoeff_nonneg _) (by rw [tone_origin, dyadicAmp, Complex.ofReal_re]; positivity)
  have hb := h.summable.sum_le_tsum {0} (fun n _ => hh n)
  rw [Finset.sum_singleton, h.tsum_eq, tone_origin, dyadicAmp, Complex.ofReal_re,
    freeCoeff, harmonicIndex, axial_eigen] at hb
  refine le_trans (le_of_eq ?_) hb
  push_cast
  norm_num
  field_simp
  norm_num

/-- Przykład nie zależy od N. Średnia ciągła jest zerowa i potencjał
w zerze jest dodatni. Po centrowaniu odzyskujemy zbieżność rzędu h². -/
theorem fixedSignal_repair (N : ℕ) (x : Grid N) :
    |scaledGreen (spacing N) (centre (sampleField N fixedSignal)) x -
        periodicPotential fixedSignal (node N x)| ≤
      spacing N ^ 2 * (nyquistConstant + 3 * Real.pi ^ 2 / 8) := by
  have h := series_rates N harmonicIndex dyadicAmp dyadic_norm_sum.summable
    dyadic_moment_sum.summable x
  rw [seriesRate, dyadic_norm_sum.tsum_eq, dyadic_moment_sum.tsum_eq] at h
  exact h.trans_eq (by ring)

/-- Ten sam profil główny co dla osiowych wielomianów. -/
theorem fixedSignal_sharp :
    Tendsto (fun N =>
      (scaledGreen (spacing N) (centre (sampleField N fixedSignal)) 0 -
        periodicPotential fixedSignal 0) / spacing N ^ 2) atTop (𝓝 (1 / 12)) := by
  have hb : seriesCorrection harmonicIndex dyadicAmp 0 = 1 / 12 := by
    have he (n : ℕ) : bias (harmonicIndex n) * tone (harmonicIndex n) (dyadicAmp n) 0 =
        1 / 12 * ‖dyadicAmp n‖ := by
      rw [harmonicIndex, axial_bias (Nat.succ_pos n), tone_origin, dyadic_norm, dyadicAmp,
        Complex.ofReal_re]
    simp only [seriesCorrection, he, tsum_mul_left, dyadic_norm_sum.tsum_eq, mul_one]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [series_sharp harmonicIndex dyadicAmp dyadic_norm_sum.summable
    dyadic_moment_sum.summable ε hε] with N hN
  have h := hN 0
  rw [node_zero, hb] at h
  rw [Real.dist_eq]
  exact h

/-- Ustalone analityczne dane neutralne w kontinuum. Bez centrowania
błąd nie dąży do zera pomimo wykładniczo zanikającej średniej kratowej. -/
theorem fixedSignal_obstruction :
    ContDiff ℝ ω (torusLift fixedSignal) ∧ mean (torusLift fixedSignal) = 0 ∧
    ∀ N, 0 < sampledMean N ∧ sampledMean N ≤ (1 / 2 : ℝ) ^ N ∧
      lapGreen (sampleField N fixedSignal) = 0 ∧
      1 / (8 * Real.pi ^ 2) ≤ |scaledGreen (spacing N) (sampleField N fixedSignal) 0 -
        periodicPotential fixedSignal 0| := by
  refine ⟨fixedSignal_analytic, fixedSignal_mean, fun N => ?_⟩
  have h := sampledMean_bounds N
  refine ⟨lt_of_lt_of_le (by positivity) h.1, h.2, fixedSignal_raw N, ?_⟩
  rw [scaledGreen, fixedSignal_raw, Pi.zero_apply, mul_zero, zero_sub, abs_neg]
  exact fixedSignal_potential.trans (le_abs_self _)

end SeedCore.V5.B8Green

end
