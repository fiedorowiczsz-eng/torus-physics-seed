import SeedCore.V5.EYMH.B4MetricSeed
import SeedCore.V5.EYMH.B4MetricExterior

/-! Exact optical Schwarzschild example in the notation of the base module. -/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter SeedCore.L5_UnifiedEYMHPlebanski
open scoped Topology

variable {m q : ℝ}

theorem schwarzschild_radius (m : ℝ) (hq : 0 < q) :
    exteriorR m 0 q = q * schwPsi m q ^ 2 := by
  unfold exteriorR schwPsi
  field_simp
  ring

theorem schwarzschild_slope (m : ℝ) (hq : 0 < q) :
    exteriorSlope m 0 q = (1 - m / (2 * q)) * schwPsi m q := by
  unfold exteriorSlope schwPsi
  field_simp
  ring

theorem schwarzschild_positive (hm : 0 ≤ m) (hq : 0 < q) (hout : m < 2 * q) :
    0 < exteriorR m 0 q ∧ 0 < exteriorSlope m 0 q := by
  have hp : 0 < schwPsi m q := by unfold schwPsi; positivity
  have hn := sub_pos.mpr ((div_lt_one (mul_pos (by norm_num : (0 : ℝ) < 2) hq)).mpr hout)
  rw [schwarzschild_radius m hq, schwarzschild_slope m hq]
  exact ⟨mul_pos hq (pow_pos hp 2), mul_pos hn hp⟩

theorem schwarzschild_seed_index (hm : 0 ≤ m) (hq : 0 < q) :
    exteriorIndex m 0 q = schwIndex m q := by
  have hp : 0 < schwPsi m q := by unfold schwPsi; positivity
  rw [exteriorIndex, schwarzschild_radius m hq, mul_div_cancel_left₀ _ hq.ne',
    schwarzschild_slope m hq, schwIndex_explicit]
  change (schwPsi m q ^ 2) ^ 2 / ((1 - m / (2 * q)) * schwPsi m q) =
    schwPsi m q ^ 3 / (1 - m / (2 * q))
  rw [← pow_mul, show 2 * 2 = 3 + 1 by decide, pow_succ, mul_div_mul_right _ _ hp.ne']

/-- For m > 0 the original areal chart is anisotropic at every r > 2m. -/
theorem schwarzschild_no_scalar {r σ : ℝ} (hm : 0 < m) (hout : 2 * m < r) (hs : 0 < σ) :
    ¬ ∃ e u, Realizes (metric (exteriorA m 0 r) (exteriorB m 0 r) r σ) r σ
      (scalar e) (scalar u) := by
  have hr := (mul_pos (by norm_num : (0 : ℝ) < 2) hm).trans hout
  have ha : 0 < exteriorA m 0 r := by
    rw [exteriorA, zero_div, add_zero]
    exact sub_pos.mpr ((div_lt_one hr).mpr hout)
  have hl : exteriorA m 0 r < 1 := by
    rw [exteriorA, zero_div, add_zero]
    exact sub_lt_self _ (div_pos (mul_pos (by norm_num) hm) hr)
  apply no_areal_scalar ha (inv_pos.mpr ha) hr hs
  rw [ne_eq, inv_eq_one]
  exact hl.ne

/-- All Maxwell equations, in the same exterior, now with the single exact
SEED function schwIndex after the proved radial coordinate transformation. -/
theorem schwarzschild_maxwell_iff {x : Point} (hm : 0 ≤ m) (hx : Polar x)
    (hout : m < 2 * x 1) {F : Tensor}
    (hs : ∀ᶠ y in 𝓝 (radialMap (exteriorR m 0) x), Skew (F y)) (J : Current) :
    MaxwellAt (areal (exteriorA m 0) (exteriorB m 0)).metricField F J
      (radialMap (exteriorR m 0) x) ↔
      OpticalAt (fun q => scalar (schwIndex m q))
        (readE (pull (exteriorR m 0) F)) (readB (pull (exteriorR m 0) F))
        ((inRadius (exteriorA m 0) (exteriorB m 0) (exteriorR m 0)).flatSource
          (pullCurrent (exteriorR m 0) J) x) x := by
  obtain ⟨hr, hu⟩ := schwarzschild_positive hm hx.1 hout
  have hc := exterior_near hx.1 hr hu
  have hi : LocalIsotropy (exteriorA m 0) (exteriorB m 0) (exteriorR m 0) (x 1) :=
    hc.mono fun _ h => exterior_isotropic h.1 h.2.1 h.2.2
  have hd := exteriorB_diff hr hi.self_of_nhds.aPos
  refine radial_medium_iff (hi.regular hd) (hi.chart hx.2) ?_ hs J
  filter_upwards [hc] with t ht
  rw [exterior_index_eq ht.1 ht.2.1 ht.2.2, schwarzschild_seed_index hm ht.1]

end SeedCore.V5.B4Metric
