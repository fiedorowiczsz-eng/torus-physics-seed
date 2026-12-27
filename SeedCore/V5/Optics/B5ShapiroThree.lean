import SeedCore.V5.Optics.B5ShapiroPackets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
Trzy sąsiednie liczby falowe k,l,2l−k. W próżni porównujemy k i l.
W izotropowym materiale dobieramy indeks według próżniowych częstości
tak, aby l miało częstość pierwszej fali. Otrzymujemy dwa pomiary
grupowe z równą szerokością przedziału i dokładnie wspólną nośną.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology

def tuned (k l : ℝ) : ℝ := omega 1 l / omega 1 k

def nextFrequency (k l : ℝ) : ℝ := omega (tuned k l) (2 * l - k)

def leftSpeed (k l : ℝ) : ℝ := (omega 1 l - omega 1 k) / (l - k)

def rightSpeed (k l : ℝ) : ℝ := (nextFrequency k l - omega 1 k) / (l - k)

/-- Iloraz zmian odwrotności prędkości przez zmianę współczynnika. -/
def slowDifference (a b ν : ℝ) : ℝ := (b⁻¹ - a⁻¹) / (ν - 1)

def threeFactor (k l : ℝ) : ℝ := slowDifference (leftSpeed k l) (rightSpeed k l) (tuned k l)

variable {k l : ℝ}

theorem tuned_match (hs : omega 1 k ≠ 0) (ht : omega 1 l ≠ 0) :
    omega (tuned k l) l = omega 1 k := by
  rw [show omega (tuned k l) l = omega 1 l / tuned k l by simp [omega], tuned]
  field_simp

theorem three_trig (k l : ℝ) :
    omega 1 l ^ 2 - omega 1 k * omega 1 (2 * l - k) =
      4 * sin ((l - k) / 2) ^ 2 := by
  have he (x d : ℝ) : sin (x - d) * sin (x + d) = sin x ^ 2 - sin d ^ 2 := by
    rw [sin_sub, sin_add]
    linear_combination sin x ^ 2 * sin_sq_add_cos_sq d - sin d ^ 2 * sin_sq_add_cos_sq x
  have hx := he (l / 2) ((l - k) / 2)
  rw [show l / 2 - (l - k) / 2 = k / 2 by ring,
    show l / 2 + (l - k) / 2 = (2 * l - k) / 2 by ring] at hx
  unfold omega
  linear_combination -4 * hx

private theorem next_eq (k l : ℝ) :
    nextFrequency k l = omega 1 (2 * l - k) / tuned k l := by simp [nextFrequency, omega]

private theorem speed_identity {s t u h c : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hh : h ≠ 0)
    (he : t ^ 2 - s * u = h ^ 2 * c) :
    (t - s) / h * ((t - s) / h - (u / (t / s) - s) / h) =
      (t / s - 1) * (s / t * c) := by
  calc
    _ = (t / s - 1) * (s / t * ((t ^ 2 - s * u) / h ^ 2)) := by
      field_simp
      ring
    _ = _ := by rw [he, mul_div_cancel_left₀ _ (pow_ne_zero _ hh)]

/-- Kluczowe dokładne skrócenie dla trzech modów. -/
theorem three_identity (hs : omega 1 k ≠ 0) (ht : omega 1 l ≠ 0) (hl : l ≠ k) :
    leftSpeed k l * (leftSpeed k l - rightSpeed k l) =
      (tuned k l - 1) * (omega 1 k / omega 1 l * sinc ((l - k) / 2) ^ 2) := by
  rw [leftSpeed, rightSpeed, next_eq, tuned]
  apply speed_identity hs ht (sub_ne_zero.mpr hl)
  have hn := sub_ne_zero.mpr hl
  rw [three_trig, sinc_of_ne_zero (by positivity)]
  field_simp
  ring

theorem tuned_limit (hs : omega 1 k ≠ 0) :
    Tendsto (tuned k) (𝓝[≠] k) (𝓝 1) := by
  have hh := (omega_derivative 1 k).continuousAt.tendsto.div_const (omega 1 k)
  rw [div_self hs] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem next_limit (hs : omega 1 k ≠ 0) :
    Tendsto (nextFrequency k) (𝓝[≠] k) (𝓝 (omega 1 k)) := by
  have hu : ContinuousAt (fun l : ℝ => omega 1 (2 * l - k)) k := by unfold omega; fun_prop
  have hh := (hu.tendsto.mono_left (nhdsWithin_le_nhds (s := ({k} : Set ℝ)ᶜ))).div
    (tuned_limit hs) one_ne_zero
  rw [show 2 * k - k = k by ring, div_one] at hh
  exact hh.congr (fun l => (next_eq k l).symm)

theorem left_limit (k : ℝ) :
    Tendsto (leftSpeed k) (𝓝[≠] k) (𝓝 (cos (k / 2))) := by
  have hu := (omega_derivative 1 k).tendsto_slope
  rw [div_one] at hu
  exact hu.congr (fun l => slope_def_field _ _ _)

private theorem coef_limit (hs : omega 1 k ≠ 0) :
    Tendsto (fun l => omega 1 k / omega 1 l * sinc ((l - k) / 2) ^ 2)
      (𝓝[≠] k) (𝓝 1) := by
  have hc : ContinuousAt (fun l => omega 1 k / omega 1 l * sinc ((l - k) / 2) ^ 2) k := by
    have hu : Continuous (fun l : ℝ => sinc ((l - k) / 2)) :=
      continuous_sinc.comp (by fun_prop : Continuous (fun l : ℝ => (l - k) / 2))
    exact (continuousAt_const.div (omega_derivative 1 k).continuousAt hs).mul (hu.continuousAt.pow 2)
  simpa only [div_self hs, sub_self, zero_div, sinc_zero, one_pow, mul_one] using
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({k} : Set ℝ)ᶜ)))

theorem right_limit (hs : omega 1 k ≠ 0) (hc : 0 < cos (k / 2)) :
    Tendsto (rightSpeed k) (𝓝[≠] k) (𝓝 (cos (k / 2))) := by
  have ha := left_limit k
  have hh := ha.sub ((((tuned_limit hs).sub_const 1).mul (coef_limit hs)).div ha hc.ne')
  simp only [sub_self, zero_mul, zero_div, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin, ha.eventually_ne hc.ne',
    nhdsWithin_le_nhds ((omega_derivative 1 k).continuousAt.eventually_ne hs)] with l hl hx ht
  simp only [Pi.div_apply]
  rw [← three_identity hs ht hl, mul_div_cancel_left₀ _ hx]
  ring

theorem three_valid (hs : 0 < omega 1 k) (hc : 0 < cos (k / 2)) :
    ∀ᶠ l in 𝓝[≠] k, 0 < omega 1 l ∧ 0 < nextFrequency k l ∧
      0 < tuned k l ∧ tuned k l ≠ 1 ∧ 0 < leftSpeed k l ∧ 0 < rightSpeed k l := by
  have hu := (omega_derivative 1 k).continuousAt
  filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt hu hs),
    (next_limit hs.ne').eventually (lt_mem_nhds hs),
    (left_limit k).eventually (lt_mem_nhds hc),
    (right_limit hs.ne' hc).eventually (lt_mem_nhds hc)] with l hx hy ha hb
  refine ⟨hx, hy, div_pos hx hs, ?_, ha, hb⟩
  intro he
  have hz : omega 1 l = omega 1 k := (div_eq_one_iff_eq hs.ne').mp he
  simp [leftSpeed, hz] at ha

theorem three_factor_eq (hs : omega 1 k ≠ 0) (ht : omega 1 l ≠ 0) (hl : l ≠ k)
    (hn : tuned k l ≠ 1) (ha : leftSpeed k l ≠ 0) (hb : rightSpeed k l ≠ 0) :
    threeFactor k l = (omega 1 k / omega 1 l * sinc ((l - k) / 2) ^ 2) /
      (leftSpeed k l ^ 2 * rightSpeed k l) := by
  generalize he : omega 1 k / omega 1 l * sinc ((l - k) / 2) ^ 2 = z
  have hv := three_identity hs ht hl
  rw [he] at hv
  have hν := sub_ne_zero.mpr hn
  rw [threeFactor, slowDifference]
  field_simp
  linarith

/-- Ustalone trzy sąsiednie mody na każdej kracie wystarczą.
Nie wykonujemy osobnej granicy po szerokości pakietu dla każdego ośrodka. -/
theorem three_factor_limit (hs : 0 < omega 1 k) (hc : 0 < cos (k / 2)) :
    Tendsto (threeFactor k) (𝓝[≠] k) (𝓝 ((cos (k / 2) ^ 3)⁻¹)) := by
  have hh := (coef_limit hs.ne').div (((left_limit k).pow 2).mul (right_limit hs.ne' hc))
    (by positivity)
  rw [← pow_succ, one_div] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin, three_valid hs hc] with l hl hv
  obtain ⟨ht, _, _, hn, ha, hb⟩ := hv
  exact (three_factor_eq hs.ne' ht.ne' hl hn ha.ne' hb.ne').symm

end SeedCore.V5.B5Shapiro
