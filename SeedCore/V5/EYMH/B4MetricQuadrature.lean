import SeedCore.V5.EYMH.B4MetricIsotropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
For any positive continuous radial coefficient on an open interval, construct
an increasing isotropic radius by quadrature and invert it locally.  The
normalization ρ(r₀) = q₀ is arbitrary.  No inverse or radius ODE is postulated.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter Set
open scoped Topology

def isoRadius (B : ℝ → ℝ) (r₀ q₀ r : ℝ) : ℝ :=
  q₀ * Real.exp (∫ s in r₀..r, Real.sqrt (B s) / s)

@[simp] theorem isoRadius_base (B : ℝ → ℝ) (r₀ q₀ : ℝ) :
    isoRadius B r₀ q₀ r₀ = q₀ := by simp [isoRadius]

theorem isoRadius_pos (B : ℝ → ℝ) (r₀ r : ℝ) {q₀ : ℝ} (hq : 0 < q₀) :
    0 < isoRadius B r₀ q₀ r := mul_pos hq (Real.exp_pos _)

theorem isoRadius_deriv {B : ℝ → ℝ} {r₀ : ℝ} (hr : 0 < r₀)
    (hc : ∀ᶠ r in 𝓝 r₀, ContinuousAt B r) (q₀ : ℝ) :
    ∀ᶠ r in 𝓝 r₀, HasStrictDerivAt (isoRadius B r₀ q₀)
      (isoRadius B r₀ q₀ r * Real.sqrt (B r) / r) r := by
  let k := fun s => Real.sqrt (B s) / s
  have hk : ∀ᶠ r in 𝓝 r₀, ContinuousAt k r := by
    filter_upwards [hc, lt_mem_nhds hr] with r hb hp
    exact hb.sqrt.div continuousAt_id hp.ne'
  obtain ⟨l, u, h₀, hI⟩ := hk.exists_Ioo_subset
  have hi : ContinuousOn k (Ioo l u) := fun r h =>
    (show ContinuousAt k r from hI h).continuousWithinAt
  filter_upwards [Ioo_mem_nhds h₀.1 h₀.2] with r h
  have hsub : uIcc r₀ r ⊆ Ioo l u := OrdConnected.uIcc_subset inferInstance h₀ h
  have hint : IntervalIntegrable k MeasureTheory.volume r₀ r :=
    (hi.mono hsub).intervalIntegrable
  have hd := intervalIntegral.integral_hasStrictDerivAt_right hint
    (hi.stronglyMeasurableAtFilter isOpen_Ioo r h) (hI h)
  refine (hd.exp.const_mul q₀).congr_deriv ?_
  dsimp only [k, isoRadius]
  ring

theorem isotropic_radius_exists {A B : ℝ → ℝ} {r₀ q₀ : ℝ} (hr : 0 < r₀) (hq : 0 < q₀)
    (ha : 0 < A r₀) (hb : 0 < B r₀) (hca : ContinuousAt A r₀)
    (hcb : ∀ᶠ r in 𝓝 r₀, ContinuousAt B r) :
    ∃ R : ℝ → ℝ, R q₀ = r₀ ∧ LocalIsotropy A B R q₀ ∧
      (∀ᶠ r in 𝓝 r₀, R (isoRadius B r₀ q₀ r) = r) ∧
      (∀ᶠ q in 𝓝 q₀, isoRadius B r₀ q₀ (R q) = q) := by
  let P := isoRadius B r₀ q₀
  have hp (r : ℝ) : 0 < P r := isoRadius_pos B r₀ r hq
  have hp₀ : P r₀ = q₀ := isoRadius_base B r₀ q₀
  have hd : ∀ᶠ r in 𝓝 r₀, HasStrictDerivAt P (P r * Real.sqrt (B r) / r) r :=
    isoRadius_deriv hr hcb q₀
  have h₀ := hd.self_of_nhds
  have hn := (div_pos (mul_pos (hp r₀) (Real.sqrt_pos.mpr hb)) hr).ne'
  let R := h₀.localInverse P (P r₀ * Real.sqrt (B r₀) / r₀) r₀ hn
  have hl : ∀ᶠ r in 𝓝 r₀, R (P r) = r := h₀.eventually_left_inverse hn
  have hi : ∀ᶠ q in 𝓝 (P r₀), P (R q) = q := h₀.eventually_right_inverse hn
  have hmap : map P (𝓝 r₀) = 𝓝 q₀ := (h₀.map_nhds_eq hn).trans (congrArg nhds hp₀)
  rw [hp₀] at hi
  refine ⟨R, hp₀ ▸ hl.self_of_nhds, ?_, hl, hi⟩
  unfold LocalIsotropy
  rw [← hmap, eventually_map]
  filter_upwards [hd, hl.eventually_nhds, lt_mem_nhds hr,
    continuousAt_const.eventually_lt hca ha,
    continuousAt_const.eventually_lt hcb.self_of_nhds hb] with r hdr hinv hr' ha' hb'
  have hn' := (div_pos (mul_pos (hp r) (Real.sqrt_pos.mpr hb')) hr').ne'
  have hR : HasStrictDerivAt R (P r * Real.sqrt (B r) / r)⁻¹ (P r) :=
    hdr.to_local_left_inverse hn' hinv
  have he := hinv.self_of_nhds
  refine ⟨hp r, he.symm ▸ hr', ?_, ?_, ?_⟩
  · rw [he]
    exact ha'
  · rw [he]
    exact hb'
  · rw [he]
    simpa only [inv_div] using hR

end SeedCore.V5.B4Metric
