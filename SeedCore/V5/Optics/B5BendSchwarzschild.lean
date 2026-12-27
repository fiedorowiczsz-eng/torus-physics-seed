import SeedCore.V5.Optics.B5BendEscape

/-!
# Sharp exterior scattering threshold for isotropic Schwarzschild

With the areal radius u, the critical numerator factors as
(u - 3 M)² (u + 6 M). Equality with the photon impact is excluded by a
differential inequality at the double root.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend.Schwarzschild

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_UnifiedEYMHPlebanski
open Trap

def photon (M : ℝ) : ℝ := M * (2 + √3) / 2

variable {M b r : ℝ}

theorem photon_gt (hM : 0 < M) : M < photon M := by
  unfold photon
  nlinarith [mul_pos hM (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]

theorem photon_eq (M : ℝ) :
    4 * photon M ^ 2 - 8 * M * photon M + M ^ 2 = 0 := by
  unfold photon
  linear_combination M ^ 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

theorem area_at_photon (hM : 0 < M) : areaRadius M (photon M) = 3 * M := by
  have hp := hM.trans (photon_gt hM)
  unfold areaRadius
  field_simp
  nlinarith [photon_eq M]

theorem critical_sq (hM : 0 < M) :
    opticalRadius (schwIndex M) (photon M) ^ 2 = 27 * M ^ 2 :=
  (schw_photon_bound hM (by linarith [photon_gt hM] : M < 2 * photon M)).2.mpr
    (area_at_photon hM)

theorem regular (hM : 0 < M) (hr : M / 2 < r) :
    HasDerivAt (schwIndex M) (schwIndexRadialDeriv M r) r ∧
    ContinuousAt (schwIndexRadialDeriv M) r := by
  have hp : 0 < r := by linarith
  have hu : 0 < 1 - M / (2 * r) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hd : ContinuousAt (fun t => M / (2 * t)) r :=
    continuousAt_const.div (continuousAt_id.const_mul 2) (mul_pos two_pos hp).ne'
  have h₁ : ContinuousAt (fun t => -(M / t ^ 2)) r :=
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hp.ne')).neg
  exact ⟨schwIndex_radial_hasDerivAt M hp.ne' hu.ne',
    ((h₁.mul ((hd.const_add 1).pow 2)).mul (hd.const_sub 2)).div
      ((hd.const_sub 1).pow 2) (pow_ne_zero 2 hu.ne')⟩

theorem area_deriv (hM : 0 < M) (hr : M / 2 < r) :
    HasDerivAt (fun t => areaRadius M t - 3 * M) (1 - (M / (2 * r)) ^ 2) r := by
  have hp : 0 < r := by linarith
  have hd := (hasDerivAt_const r M).div ((hasDerivAt_id r).const_mul 2) (mul_pos two_pos hp).ne'
  refine (((hasDerivAt_id r).mul ((hd.const_add 1).pow 2)).sub_const (3 * M)).congr_deriv ?_
  norm_num
  field_simp
  ring

theorem area_ge (hM : 0 < M) (hr : M / 2 < r) : r ≤ areaRadius M r := by
  have hp : 0 < r := by linarith
  exact le_mul_of_one_le_right hp.le
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity : 0 ≤ M / (2 * r))))

theorem area_above_horizon (hM : 0 < M) (hr : M / 2 < r) : 2 * M < areaRadius M r := by
  have hp : 0 < r := by linarith
  have hu : 0 < 1 - M / (2 * r) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  apply sub_pos.mp
  rw [show areaRadius M r - 2 * M = r * (1 - M / (2 * r)) ^ 2 by
    unfold areaRadius; field_simp; ring]
  exact mul_pos hp (sq_pos_of_pos hu)

private theorem slope_identity (hM : 0 < M) (hr : M / 2 < r) :
    let t := M / (2 * r)
    slope (schwIndex M) (schwIndexRadialDeriv M) r * (1 - t) ^ 2 =
      (1 + t) ^ 2 * (1 - 4 * t + t ^ 2) := by
  intro t
  have hp : 0 < r := by linarith
  have hu : 0 < 1 - t := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hx : M / r ^ 2 = 2 * t / r := by unfold t; ring
  rw [slope, schwIndex_explicit, schwIndexRadialDeriv, hx]
  change ((1 + t) ^ 3 / (1 - t) + r *
    (-(2 * t / r) * (1 + t) ^ 2 * (2 - t) / (1 - t) ^ 2)) * (1 - t) ^ 2 = _
  rw [add_mul, mul_assoc r, div_mul_cancel₀ _ (sq_pos_of_pos hu).ne',
    sq (1 - t), ← mul_assoc, div_mul_cancel₀ _ hu.ne']
  field_simp
  ring

theorem photon_slope (hM : 0 < M) :
    slope (schwIndex M) (schwIndexRadialDeriv M) (photon M) = 0 := by
  have hr := photon_gt hM
  have hp := hM.trans hr
  have ht : 1 - 4 * (M / (2 * photon M)) + (M / (2 * photon M)) ^ 2 = 0 := by
    field_simp
    linarith [photon_eq M]
  have h := slope_identity hM ((half_lt_self hM).trans hr)
  have he : 0 < 1 - M / (2 * photon M) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  dsimp only at h
  rw [ht, mul_zero, mul_eq_zero_iff_right (sq_pos_of_pos he).ne'] at h
  exact h

private theorem cutoff_bound {c : ℝ} (hM : 0 < M) (hc : photon M < c) :
    let t := M / (2 * c)
    0 < 1 - 4 * t + t ^ 2 ∧ 1 - 4 * t + t ^ 2 ≤ 1 := by
  intro t
  have hr := photon_gt hM
  have hp : 0 < c := by linarith
  have ht : t < 1 / 2 := (div_lt_iff₀ (by positivity : 0 < 2 * c)).mpr (by linarith)
  have ht₀ : 0 < t := by unfold t; positivity
  have hprod := mul_pos (sub_pos.mpr hc) (show 0 < 4 * c + 4 * photon M - 8 * M by linarith)
  have hpos : 0 < 4 * c ^ 2 - 8 * M * c + M ^ 2 := by nlinarith [photon_eq M]
  constructor
  · unfold t
    field_simp
    linarith
  · nlinarith

private theorem exterior_bounds {c : ℝ} (hM : 0 < M) (hc : photon M < c) (hr : c ≤ r) :
    let t := M / (2 * c)
    let d := 1 - 4 * t + t ^ 2
    (d ≤ schwIndex M r ∧ schwIndex M r ≤ 8) ∧
    (d ≤ slope (schwIndex M) (schwIndexRadialDeriv M) r ∧
      slope (schwIndex M) (schwIndexRadialDeriv M) r ≤ 8) := by
  intro t d
  let z := M / (2 * r)
  have hp := photon_gt hM
  have hc' : 0 < c := by linarith
  have hr' : 0 < r := by linarith
  have ht : t < 1 / 2 := (div_lt_iff₀ (by positivity : 0 < 2 * c)).mpr (by linarith)
  have hz : z ≤ t := div_le_div_of_nonneg_left hM.le (by positivity) (by linarith)
  have hz₀ : 0 < z := by unfold z; positivity
  have hd : 0 < d ∧ d ≤ 1 := cutoff_bound hM hc
  have hh : 0 < 1 - z := by linarith
  have hv : schwIndex M r = (1 + z) ^ 3 / (1 - z) := schwIndex_explicit _ _
  have hn : 1 ≤ schwIndex M r := by
    rw [hv, one_le_div hh]
    exact (show 1 - z ≤ 1 by linarith).trans (one_le_pow₀ (by linarith))
  have hu : schwIndex M r ≤ 8 := by
    rw [hv, div_le_iff₀ hh]
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 1 + z by linarith)
      (show 1 + z ≤ 3 / 2 by linarith) 3
    linarith
  refine ⟨⟨hd.2.trans hn, hu⟩, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
    have h := slope_identity hM (show M / 2 < r by linarith)
    change slope (schwIndex M) (schwIndexRadialDeriv M) r * (1 - z) ^ 2 =
      (1 + z) ^ 2 * (1 - 4 * z + z ^ 2) at h
    rw [h, mul_comm d]
    have hdz : d ≤ 1 - 4 * z + z ^ 2 := by
      unfold d
      nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 4 - t - z by linarith)]
    exact mul_le_mul (by nlinarith) hdz hd.1.le (sq_nonneg _)
  · have hg : schwIndexRadialDeriv M r ≤ 0 := by
      change -(M / r ^ 2) * (1 + z) ^ 2 * (2 - z) / (1 - z) ^ 2 ≤ 0
      have hh' : 0 ≤ 2 - z := by linarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)) hh')
        (sq_nonneg _)
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr'.le hg)).trans hu

theorem supercritical (hM : 0 < M) (hb : 0 < b) (h : 27 * M ^ 2 < b ^ 2) :
    ∃ E : Outer (schwIndex M) (schwIndexRadialDeriv M) b, photon M < E.cut := by
  have hp := (half_lt_self hM).trans (photon_gt hM)
  obtain ⟨c, hc, hcb⟩ := exterior_cut hb ((critical_sq hM).trans_lt h)
    (regular hM hp).1.continuousAt
  have hc' : 0 < c := by linarith
  refine ⟨⟨c, 1 - 4 * (M / (2 * c)) + (M / (2 * c)) ^ 2, 8, hb, hc',
    (cutoff_bound hM hc).1, ?_, ?_, ?_, ?_, hcb⟩, hc⟩
  · exact fun _ ht => (regular hM (hp.trans_le (hc.le.trans ht))).1
  · exact fun _ ht => (regular hM (hp.trans_le (hc.le.trans ht))).2.continuousWithinAt
  · exact fun _ ht => (exterior_bounds hM hc ht).1
  · exact fun _ ht => (exterior_bounds hM hc ht).2

private theorem critical_bound (hM : 0 < M) (hr : M / 2 < r) :
    M ^ 2 * (1 - (M / (2 * r)) ^ 2) ^ 2 * (opticalRadius (schwIndex M) r ^ 2 - 27 * M ^ 2) ≤
      (areaRadius M r - 3 * M) ^ 2 * opticalRadius (schwIndex M) r ^ 2 := by
  let u := areaRadius M r
  let z := M / (2 * r)
  let R := opticalRadius (schwIndex M) r
  have hu : 2 * M < u := area_above_horizon hM hr
  have hp : 0 < u := by linarith
  have hr' : 0 < r := by linarith
  have hz : z < 1 := (div_lt_one (by positivity : 0 < 2 * r)).mpr (by linarith)
  have hz₀ : 0 < z := by unfold z; positivity
  have hf : (R ^ 2 - 27 * M ^ 2) * (u - 2 * M) = (u - 3 * M) ^ 2 * (u + 6 * M) :=
    schw_factorization hr' (by linarith)
  have he : R ^ 2 * (u - 2 * M) = u ^ 3 := by linear_combination hf
  have hs : (1 - z ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hh : M ^ 2 * (1 - z ^ 2) ^ 2 * (u + 6 * M) ≤ u ^ 3 := by
    have h₁ := mul_le_of_le_one_right (sq_nonneg M) hs
    have h₂ : u + 6 * M ≤ 4 * u := by linarith
    have h₃ : 4 * M ^ 2 ≤ u ^ 2 := by nlinarith
    exact (mul_le_mul h₁ h₂ (by linarith) (sq_nonneg M)).trans (by
      nlinarith [mul_le_mul_of_nonneg_right h₃ hp.le])
  change M ^ 2 * (1 - z ^ 2) ^ 2 * (R ^ 2 - 27 * M ^ 2) ≤ (u - 3 * M) ^ 2 * R ^ 2
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hu)
  rw [mul_assoc (M ^ 2 * _), hf, mul_assoc ((u - 3 * M) ^ 2), he,
    mul_left_comm (M ^ 2 * _)]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem scattering_iff (hM : 0 < M) (hb : 0 < b) :
    Nonempty (Escape (schwIndex M) (schwIndexRadialDeriv M) (M / 2) b) ↔
      27 * M ^ 2 < b ^ 2 := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨s, hs⟩ := P.reaches_barrier
    have hr : M / 2 < P.r s := P.exterior s
    have he := (schw_photon_bound hM (show M < 2 * P.r s by linarith)).1
    rw [hs] at he
    rcases he.eq_or_lt with h | h
    · exfalso
      apply P.critical_stop (Z := fun r => areaRadius M r - 3 * M)
        (dZ := fun r => 1 - (M / (2 * r)) ^ 2) hM
      · exact fun _ h' => area_deriv hM h'
      · intro r hr heq
        exact sub_eq_zero.mpr ((schw_photon_bound hM (show M < 2 * r by linarith)).2.mp
          (heq.trans h.symm))
      · filter_upwards [eventually_gt_atTop (3 * M)] with r hr
        exact sub_ne_zero.mpr (hr.trans_le (area_ge hM (by linarith))).ne'
      · intro r hr
        rw [← h]
        exact critical_bound hM hr
    · exact h
  · intro h
    obtain ⟨E, hE⟩ := supercritical hM hb h
    exact E.scattering_exists (by linarith [photon_gt hM])

theorem normalized (M : ℝ) : Tendsto (schwIndex M) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => M / (2 * r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hi := ((h.const_add 1).pow 3).div (h.const_sub 1) (by norm_num)
  simp only [add_zero, sub_zero, one_pow, div_one] at hi
  exact hi.congr (fun r => (schwIndex_explicit M r).symm)

end SeedCore.V5.B5Bend.Schwarzschild
