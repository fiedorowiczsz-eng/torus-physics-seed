import SeedCore.V5.Optics.B5ShapiroFrequency
import SeedCore.V5.Optics.B5ShapiroObserved
import SeedCore.V5.Optics.B5ShapiroContinuum

/-!
Pierwsza wariacja opóźnienia mierzona przy ustalonej częstości fizycznej.
Łączny błąd obejmuje dyskretyzację jądra, dyspersję przestrzenną i zegar
kroku. Stała nie zależy od liczby komórek ani od chwili odczytu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder

/-- Fizyczna częstość Ω odpowiada częstości `h Ω` w jednostkach kratowych.
Czas z pochodnej po tej drugiej częstości mnożymy przez długość komórki h. -/
def physicalDelay (γ GM b L dt Ω : ℝ) (j N : ℕ) : ℝ :=
  let layers := radialStack γ GM b (radialNodes L N)
  let h := 2 * L / N
  h * deriv (observedYeeDelay (N + j + j + 2) dt j j layers (h * Ω)) 0

theorem physicalDelay_as_derivative (γ GM b L dt Ω : ℝ) (j N : ℕ) :
    let layers := radialStack γ GM b (radialNodes L N)
    let h := 2 * L / N
    physicalDelay γ GM b L dt Ω j N =
      deriv (fun t => deriv (fun u => observedPhase (N + j + j + 2) dt j j layers
        (calibrated dt (h * u)) t) Ω) 0 := by
  intro layers h
  simp_rw [observed_clock_rescale]
  exact (deriv_const_mul_field (x := 0)
    (v := observedYeeDelay (N + j + j + 2) dt j j layers (h * Ω)) h).symm

def physicalErrorConstant (γ GM b L dt Ω : ℝ) : ℝ :=
  8 * ((2 * L) ^ 3 * (|(1 + γ) * GM| / b ^ 3) / 12 +
    (dt ^ 2 + 3) * (L * Ω) ^ 2 * |shapiroIntegral γ GM b L|)

private theorem combined_error {F A I e f : ℝ}
    (hF : |F| ≤ 8) (hf : |F - 1| ≤ f) (he : |A - I| ≤ e) :
    |F * A - I| ≤ 8 * e + f * |I| := by
  calc
    _ = |F * (A - I) + (F - 1) * I| := by ring_nf
    _ ≤ |F * (A - I)| + |(F - 1) * I| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hF he (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_right hf (abs_nonneg _))

/-- Dwupunktowy pomiar 3D, pełny wskaźnik optyczny SEED i stała
fizyczna częstość. Wystarczają dwa jawne warunki rozdzielczości. -/
theorem physical_delay_error {dt Ω : ℝ} (hd : dt ≠ 0) (ho : Ω ≠ 0)
    (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (hx : |2 * L / N * Ω| < 1)
    (ht : |dt * (2 * L / N * Ω)| < 1) (j : ℕ) :
    |physicalDelay γ GM b L dt Ω j N - shapiroIntegral γ GM b L| ≤
      physicalErrorConstant γ GM b L dt Ω / (N : ℝ) ^ 2 := by
  let τ := 2 * L / N * Ω
  let k := physicalMode dt τ
  have hn : τ ≠ 0 := by unfold τ; positivity
  obtain ⟨hc, hs, ht', he, hk⟩ := resolved_frequency hd hn hx ht
  have hc' : 0 < cos (k / 2) := lt_of_lt_of_le (by norm_num) hc
  have heq : physicalDelay γ GM b L dt Ω j N = observedRadial γ GM b L dt k j N := by
    unfold physicalDelay observedRadial
    rw [show yeeOmega dt 1 k = 2 * L / N * Ω from he]
  have hτ : (τ / 2) ^ 2 = (L * Ω) ^ 2 / (N : ℝ) ^ 2 := by
    unfold τ
    rw [← div_pow]
    ring
  obtain ⟨hF, hF'⟩ := sampling_factor_error hc ht'
  have hu := hF'.trans (mul_le_mul_of_nonneg_left (hk.trans_eq hτ) (by positivity))
  rw [heq, observedRadial_eq hd hc' hs ht' γ GM b L j hN,
    scaledYeeDelay_eq hd hc' hs ht']
  refine (combined_error hF hu (radial_sum_error γ GM hb hL hN)).trans_eq ?_
  simp only [physicalErrorConstant, div_eq_mul_inv, mul_inv]
  ring

/-- Obydwa warunki rozdzielczości są w granicy automatyczne.
Nie zakładamy żadnego prawa zmiany liczby falowej przy zagęszczaniu siatki. -/
theorem physical_delay_limit {dt Ω : ℝ} (hd : dt ≠ 0) (ho : Ω ≠ 0)
    (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L) (j : ℕ → ℕ) :
    Tendsto (fun N => physicalDelay γ GM b L dt Ω (j N) N) atTop
      (𝓝 (shapiroIntegral γ GM b L)) := by
  let C := physicalErrorConstant γ GM b L dt Ω
  have hτ : Tendsto (fun N : ℕ => 2 * L / N * Ω) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_const_div_atTop_nhds_zero_nat (2 * L)).mul_const Ω
  have hdt : Tendsto (fun N : ℕ => dt * (2 * L / N * Ω)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hτ.const_mul dt
  have hz : Tendsto (fun N : ℕ => C / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hu := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow 2
    simpa only [one_div, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      div_eq_mul_inv, one_mul, inv_pow] using hu.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  have hn : |(0 : ℝ)| < 1 := by norm_num
  filter_upwards [eventually_gt_atTop 0, hτ.abs.eventually (gt_mem_nhds hn),
    hdt.abs.eventually (gt_mem_nhds hn)] with N hN hx ht
  rw [Real.norm_eq_abs]
  exact physical_delay_error hd ho γ GM hb hL hN hx ht (j N)

/-- Granica odczytów 3D zgadza się z pierwszą wariacją pełnej całki
metrycznej i z jej jawną postacią logarytmiczną. -/
theorem physical_delay_matches_continuum {dt Ω : ℝ} (hd : dt ≠ 0) (ho : Ω ≠ 0)
    (γ GM : ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L) (j : ℕ → ℕ) :
    let full := fun t => shapiroFullIntegral γ (t * GM) b L
    let D := 2 * (1 + γ) * GM * log ((L + √(L ^ 2 + b ^ 2)) / b)
    HasDerivAt full D 0 ∧
    Tendsto (fun N => physicalDelay γ GM b L dt Ω (j N) N) atTop (𝓝 (deriv full 0)) := by
  intro full D
  have hh : HasDerivAt full (shapiroIntegral γ GM b L) 0 :=
    full_shapiro_derivative γ GM hb hL.le
  refine ⟨hh.congr_deriv (shapiroIntegral_exact γ GM hb L), ?_⟩
  rw [hh.deriv]
  exact physical_delay_limit hd ho γ GM hb hL j

end SeedCore.V5.B5Shapiro
