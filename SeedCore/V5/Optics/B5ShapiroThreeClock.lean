import SeedCore.V5.Optics.B5ShapiroThree

/-!
Przeliczenie skończonych różnic częstości używa trzech siecznych tego
samego zegara. W granicy zostaje pojedynczy czynnik C w czasie Yee.
Równości obejmują skończony krok i nie wymagają rozwinięć Taylora.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology

def readClock (dt w : ℝ) : ℝ := angle dt w / dt

def clockChord (dt s t : ℝ) : ℝ :=
  cos (dt * (readClock dt s + readClock dt t) / 4) *
    sinc (dt * (readClock dt s - readClock dt t) / 4)

def clockLeft (dt k l : ℝ) : ℝ :=
  (readClock dt (omega 1 l) - readClock dt (omega 1 k)) / (l - k)

def clockRight (dt k l : ℝ) : ℝ :=
  (readClock dt (nextFrequency k l) - readClock dt (omega 1 k)) / (l - k)

def threeClockFactor (dt k l : ℝ) : ℝ :=
  slowDifference (clockLeft dt k l) (clockRight dt k l) (tuned k l)

variable {dt s t k l : ℝ}

theorem calibrated_readClock (hd : dt ≠ 0) (hs : |dt * s / 2| < 1) :
    calibrated dt (readClock dt s) = s := by
  rw [calibrated, readClock, mul_div_cancel₀ _ hd, angle_dispersion hs.le]
  field_simp

theorem clockChord_eq (hd : dt ≠ 0) (hs : |dt * s / 2| < 1) (ht : |dt * t / 2| < 1) :
    s - t = (readClock dt s - readClock dt t) * clockChord dt s t := by
  have he (x : ℝ) : sin x = x * sinc x := by
    by_cases h : x = 0
    · simp [h]
    · rw [sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  have hu (u v : ℝ) : calibrated dt u - calibrated dt v =
      (u - v) * (cos (dt * (u + v) / 4) * sinc (dt * (u - v) / 4)) := by
    rw [calibrated, calibrated, ← sub_div, ← mul_sub, sin_sub_sin,
      show (dt * u / 2 - dt * v / 2) / 2 = dt * (u - v) / 4 by ring,
      show (dt * u / 2 + dt * v / 2) / 2 = dt * (u + v) / 4 by ring, he]
    field_simp
    ring
  exact ((congrArg₂ (· - ·) (calibrated_readClock hd hs) (calibrated_readClock hd ht)).symm).trans
    (hu _ _)

theorem clockChord_self (hd : dt ≠ 0) (s : ℝ) : clockChord dt s s = clockCos dt s := by
  rw [clockChord, sub_self, mul_zero, zero_div, sinc_zero, mul_one, readClock,
    mul_add, mul_div_cancel₀ _ hd, clockCos]
  exact congrArg cos (by ring)

set_option maxHeartbeats 600000 in
private theorem clockChord_continuous (dt : ℝ) :
    Continuous (fun z : ℝ × ℝ => clockChord dt z.1 z.2) := by
  have h : Continuous (readClock dt) := by unfold readClock angle; fun_prop
  have hu : Continuous (fun z : ℝ × ℝ => dt * (readClock dt z.1 + readClock dt z.2) / 4) :=
    ((h.comp continuous_fst).add (h.comp continuous_snd)).const_mul dt |>.div_const 4
  have hv : Continuous (fun z : ℝ × ℝ => dt * (readClock dt z.1 - readClock dt z.2) / 4) :=
    ((h.comp continuous_fst).sub (h.comp continuous_snd)).const_mul dt |>.div_const 4
  have hx := (continuous_cos.comp hu).mul (continuous_sinc.comp hv)
  simp only [Function.comp_def] at hx
  unfold clockChord
  exact hx

theorem clockChord_limit {f g : ℝ → ℝ} (hd : dt ≠ 0)
    (hf : Tendsto f (𝓝[≠] k) (𝓝 s)) (hg : Tendsto g (𝓝[≠] k) (𝓝 s)) :
    Tendsto (fun u => clockChord dt (f u) (g u)) (𝓝[≠] k) (𝓝 (clockCos dt s)) := by
  have hp := hf.prodMk_nhds hg
  have hc := (clockChord_continuous dt).continuousAt (x := (s, s))
  have h := hc.tendsto.comp hp
  simpa only [Function.comp_def, clockChord_self hd] using h

private theorem convert_slow {a b x y p q r ν : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (hn : ν ≠ 1)
    (hp : a = x * p) (hq : b = y * q) (he : a - b = (x - y) * r) :
    slowDifference x y ν = slowDifference a b ν * p * q / r := by
  have h₁ := mul_ne_zero_iff.mp (hp ▸ ha : x * p ≠ 0)
  have h₂ := mul_ne_zero_iff.mp (hq ▸ hb : y * q ≠ 0)
  have hv := sub_ne_zero.mpr hn
  have hs {i j : ℝ} (hi : i ≠ 0) (hj : j ≠ 0) : j⁻¹ - i⁻¹ = (i - j) / (i * j) := by
    field_simp
  rw [slowDifference, slowDifference, hs h₁.1 h₂.1, hs ha hb, he, hp, hq]
  obtain ⟨_, hp'⟩ := h₁
  obtain ⟨_, hq'⟩ := h₂
  field_simp

theorem clock_speeds (hd : dt ≠ 0) (hs : |dt * omega 1 k / 2| < 1)
    (ht : |dt * omega 1 l / 2| < 1) (hu : |dt * nextFrequency k l / 2| < 1) :
    leftSpeed k l = clockLeft dt k l * clockChord dt (omega 1 l) (omega 1 k) ∧
    rightSpeed k l = clockRight dt k l * clockChord dt (nextFrequency k l) (omega 1 k) ∧
    leftSpeed k l - rightSpeed k l = (clockLeft dt k l - clockRight dt k l) *
      clockChord dt (omega 1 l) (nextFrequency k l) := by
  unfold leftSpeed rightSpeed clockLeft clockRight
  refine ⟨?_, ?_, ?_⟩
  · rw [clockChord_eq hd ht hs]
    ring
  · rw [clockChord_eq hd hu hs]
    ring
  · rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      clockChord_eq hd ht hu]
    ring

theorem three_bands (hs : omega 1 k ≠ 0) (ht : |dt * omega 1 k / 2| < 1) :
    ∀ᶠ l in 𝓝[≠] k, |dt * omega 1 l / 2| < 1 ∧ |dt * nextFrequency k l / 2| < 1 := by
  have hc : ContinuousAt (fun w : ℝ => |dt * w / 2|) (omega 1 k) := by fun_prop
  have he := hc.eventually_lt continuousAt_const ht
  filter_upwards [nhdsWithin_le_nhds ((omega_derivative 1 k).continuousAt.eventually he),
    (next_limit hs).eventually he] with l hl hu
  exact ⟨hl, hu⟩

theorem three_clock_limit (hd : dt ≠ 0) (hs : 0 < omega 1 k) (hc : 0 < cos (k / 2))
    (ht : |dt * omega 1 k / 2| < 1) :
    Tendsto (threeClockFactor dt k) (𝓝[≠] k)
      (𝓝 (clockCos dt (omega 1 k) * (cos (k / 2) ^ 3)⁻¹)) := by
  have hp := (clockCos_pos ht).ne'
  have hu : Tendsto (omega 1) (𝓝[≠] k) (𝓝 (omega 1 k)) :=
    (omega_derivative 1 k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hv := next_limit hs.ne'
  have hw := clockChord_limit hd hu hv
  have h := (((three_factor_limit hs hc).mul (clockChord_limit hd hu tendsto_const_nhds)).mul
    (clockChord_limit hd hv tendsto_const_nhds)).div hw hp
  rw [mul_div_cancel_right₀ _ hp, mul_comm] at h
  refine h.congr' ?_
  filter_upwards [three_valid hs hc, three_bands hs.ne' ht, hw.eventually_ne hp] with l hl hb hr
  obtain ⟨_, _, _, hn, ha, hc'⟩ := hl
  obtain ⟨h₁, h₂, h₃⟩ := clock_speeds hd ht hb.1 hb.2
  exact (convert_slow ha.ne' hc'.ne' hr hn h₁ h₂ h₃).symm

end SeedCore.V5.B5Shapiro
