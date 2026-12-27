import SeedCore.V5.Optics.B5ShapiroCentered
import SeedCore.V5.Optics.B5ShapiroProduct
import SeedCore.V5.Optics.B5ShapiroMesh

/-!
Pomiar po dowolnej liczbie kroków 3D. Na odcinku o ustalonej długości H
porównujemy czas grupowy z sumą długości optycznych pomniejszoną o czas
próżni i kontrolujemy równocześnie ubytek mocy transmitowanej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Set

private theorem scale_sub {x y u v z H N A : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hx : |x - u| ≤ A / N) (hy : |y - v| ≤ A / N) :
    |H / N * cos z * (x - y) - cos z * (H / N * (u - v))| ≤ 2 * H * A / N ^ 2 := by
  have hh : |x - u + -(y - v)| ≤ A / N + A / N := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add hx hy
  rw [show H / N * cos z * (x - y) - cos z * (H / N * (u - v)) =
    H / N * (cos z * (x - u + -(y - v))) by ring, abs_mul, abs_mul,
    abs_of_pos (div_pos hH hN)]
  have he := (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one z)).trans hh
  exact (mul_le_mul_of_nonneg_left he (div_pos hH hN).le).trans_eq (by ring)

variable {K M B D H dt Ω w : ℝ} {N : ℕ} {ns : List ℝ}

/-- Przygotowana obserwacja na torusie o okresie N + 2 j + 2. -/
theorem observed_power_loss {W : List (ℝ × ℝ)} (hw : OpenBand w)
    (ht : |dt * w / 2| < 1) (he : W.length = N)
    (hW : ∀ z ∈ W, 0 < z.1 ∧ 0 < z.2) (j : ℕ) :
    |Complex.normSq (observedT (N + j + j + 2) dt j j W w) - 1| =
      ‖reflection w W‖ ^ 2 := by
  rw [observedT, measuredScatter_eq hw ht hW j j (by omega) (by omega)]
  change |Complex.normSq (transmission w W) - 1| = _
  rw [show Complex.normSq (transmission w W) - 1 = -Complex.normSq (reflection w W)
      by linarith [scattering_power hw W], abs_neg, Complex.normSq_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)]

def columnError (H K M B : ℝ) : ℝ := 2 * H * (2 * diagConstant K M B * B ^ 2)
def powerError (M B : ℝ) : ℝ := (4 * M * B ^ 2) ^ 2

set_option maxHeartbeats 900000 in
/-- Jednostajny błąd drugiego rzędu dla dowolnych dodatnich warstw
izotropowych ograniczonych przez K. Nie ma warunku małości kontrastu. -/
theorem measured_estimate (hK : 1 ≤ K) (hM : UniformCell K M)
    (hm : Mesh B D M N) (hH : 0 < H) (hd : dt ≠ 0) (ht : |dt| ≤ D)
    (ho : Ω ≠ 0) (hp : |H * Ω| ≤ B)
    (hn : ∀ n ∈ ns, 0 < n ∧ n ≤ K) (he : ns.length = N) (j : ℕ) :
    let h := H / N
    let W := isotropic ns
    |measuredSlope (N + j + j + 2) dt j j W h Ω -
      cos (dt * (h * Ω) / 2) * (h * lowDelay W)| ≤ columnError H K M B / (N : ℝ) ^ 2 ∧
    |Complex.normSq (observedT (N + j + j + 2) dt j j W (calibrated dt (h * Ω))) - 1| ≤
      powerError M B / (N : ℝ) ^ 2 := by
  intro h W
  let w := calibrated dt (h * Ω)
  have hN := hm.positive
  have hB := (abs_nonneg _).trans hp
  have hK' := zero_le_one.trans hK
  have hτ : h * Ω ≠ 0 := by unfold h; positivity
  obtain ⟨hw, hb, hu, hv, hs⟩ := hm.resolved hM.nonneg hd ht hτ (physical_scale hN hp)
  have hband := small_open hw hb
  have hx : ∀ n ∈ ns, n ∈ Icc 0 K := fun n h => ⟨(hn n h).1.le, (hn n h).2⟩
  have hy : ∀ n ∈ List.replicate N (1 : ℝ), n ∈ Icc 0 K := by
    intro n h'
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp h'
    exact ⟨zero_le_one, hK⟩
  have hW : ∀ z ∈ W, 0 < z.1 ∧ 0 < z.2 := by
    intro z hz
    obtain ⟨n, h', rfl⟩ := List.mem_map.mp hz
    exact ⟨(hn n h').1, (hn n h').1⟩
  have hlen : W.length = N := (isotropic_length _).trans he
  obtain ⟨X, hX, h₁, hr⟩ := column_bound hK' hM hB hw hb hN hx he hv hs
  obtain ⟨Y, hY, h₂, _⟩ := column_bound hK' hM hB hw hb hN hy (List.length_replicate ..) hv hs
  rw [isotropic_vacuum, ← hlen] at hY
  have h₂' : |(Y.da / Y.a).im - (N : ℝ)| ≤ 2 * diagConstant K M B * B ^ 2 / N := by
    simpa using h₂
  constructor
  · have hh := measuredSlope_eq (N := N + j + j + 2) (j := j) (r := j) (h := h) (Ω := Ω)
      hd hX hY hband hu hW (by omega) (by rw [isotropic_length, he]; omega)
    rw [hh, isotropic_lowDelay, he]
    exact scale_sub hH (by positivity) h₁ h₂'
  · rw [observed_power_loss hband hu hlen hW, powerError, ← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2

/-- Po połączeniu błędów dyskretyzacji zegara, transmisji oraz
kwadratury nie tracimy rzędu drugiego. -/
theorem combine_estimate {t z A I Q R S : ℝ}
    (ht : |t - cos z * A| ≤ Q / (N : ℝ) ^ 2)
    (hc : |cos z - 1| ≤ R / (N : ℝ) ^ 2)
    (hs : |A - I| ≤ S / (N : ℝ) ^ 2) :
    |t - I| ≤ (Q + S + R * |I|) / (N : ℝ) ^ 2 := by
  have h₁ : |cos z * (A - I)| ≤ S / (N : ℝ) ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hs
  have h₂ : |(cos z - 1) * I| ≤ R / (N : ℝ) ^ 2 * |I| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  rw [show t - I = (t - cos z * A) + cos z * (A - I) + (cos z - 1) * I by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ht h₁)) h₂)).trans_eq (by ring)

end SeedCore.V5.B5Shapiro
