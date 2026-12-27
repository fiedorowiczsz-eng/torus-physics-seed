import SeedCore.V5.Optics.B5BendEscape

/-!
# Sharp exterior scattering threshold for the entire PPN family

The discriminant is (1+γ)(9+γ). At γ=-1 the apparent pole at 2M is a
removable singularity of the exterior formula. We keep the original
domain r>2M when classifying that case.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend.PPN

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_CFLInstabilityAndNonlinearFermat

namespace Family

abbrev index (γ M r : ℝ) : ℝ := opticalIndex γ (-M / r)
abbrev gradient (γ M : ℝ) : ℝ → ℝ := opticalIndexRadialDeriv γ M

def photon (γ M : ℝ) : ℝ := (3 - γ + √((1 + γ) * (9 + γ))) * M / 2
def threshold (γ M : ℝ) : ℝ := 3 * photon γ M ^ 2 + 4 * γ * M * photon γ M

variable {γ M b r : ℝ}

theorem photon_bounds (hγ : -1 ≤ γ) (hM : 0 < M) :
    2 * M ≤ photon γ M ∧ photon γ M < 4 * M := by
  let d := √((1 + γ) * (9 + γ))
  have hs : d ^ 2 = (1 + γ) * (9 + γ) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hp : 0 ≤ d := Real.sqrt_nonneg _
  have hl : 4 ≤ 3 - γ + d := by nlinarith
  have hu : 3 - γ + d < 8 := by nlinarith
  change 2 * M ≤ (3 - γ + d) * M / 2 ∧ (3 - γ + d) * M / 2 < 4 * M
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hl hM.le],
    by linarith [mul_lt_mul_of_pos_right hu hM]⟩

theorem photon_gt (hγ : -1 < γ) (hM : 0 < M) : 2 * M < photon γ M := by
  have hs := Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ 1 + γ) (by linarith : 0 ≤ 9 + γ))
  have h : 4 < 3 - γ + √((1 + γ) * (9 + γ)) := by
    nlinarith [Real.sqrt_nonneg ((1 + γ) * (9 + γ))]
  unfold photon
  linarith [mul_lt_mul_of_pos_right h hM]

theorem photon_eq (hγ : -1 ≤ γ) (M : ℝ) :
    photon γ M ^ 2 + (γ - 3) * M * photon γ M - 4 * γ * M ^ 2 = 0 := by
  have hs := Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ 1 + γ) (by linarith : 0 ≤ 9 + γ))
  unfold photon
  linear_combination M ^ 2 / 4 * hs

theorem numerator_pos (hγ : -1 ≤ γ) (hM : 0 < M) (hr : 2 * M < r) :
    0 < r + 2 * γ * M := by
  nlinarith [mul_le_mul_of_nonneg_right hγ hM.le]

theorem index_sq (hγ : -1 ≤ γ) (hM : 0 < M) (hr : 2 * M < r) :
    index γ M r ^ 2 = (r + 2 * γ * M) / (r - 2 * M) := by
  have hp : 0 < r := by linarith
  have hd : 0 < r - 2 * M := by linarith
  unfold index opticalIndex
  rw [show 1 - 2 * γ * (-M / r) = (r + 2 * γ * M) / r by field_simp; ring,
    show 1 + 2 * (-M / r) = (r - 2 * M) / r by field_simp; ring,
    div_div_div_cancel_right₀ hp.ne', Real.sq_sqrt (div_pos (numerator_pos hγ hM hr) hd).le]

theorem index_ge (hγ : -1 ≤ γ) (hM : 0 < M) (hr : 2 * M < r) : 1 ≤ index γ M r := by
  have h : 1 ≤ index γ M r ^ 2 := by
    rw [index_sq hγ hM hr, le_div_iff₀ (sub_pos.mpr hr)]
    nlinarith [mul_le_mul_of_nonneg_right hγ hM.le]
  have hp : 0 ≤ index γ M r := Real.sqrt_nonneg _
  nlinarith

theorem optical_cubic (hγ : -1 ≤ γ) (hM : 0 < M) (hr : 2 * M < r) :
    opticalRadius (index γ M) r ^ 2 * (r - 2 * M) = r ^ 2 * (r + 2 * γ * M) := by
  rw [opticalRadius, mul_pow, index_sq hγ hM hr, mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hr).ne']

theorem factorization (hγ : -1 ≤ γ) (hM : 0 < M) (hr : 2 * M < r) :
    (opticalRadius (index γ M) r ^ 2 - threshold γ M) * (r - 2 * M) =
      (r - photon γ M) ^ 2 * (r + 2 * γ * M + 2 * photon γ M) := by
  rw [sub_mul, optical_cubic hγ hM hr, threshold]
  linear_combination -2 * photon γ M * photon_eq hγ M

theorem critical_sq (hγ : -1 < γ) (hM : 0 < M) :
    opticalRadius (index γ M) (photon γ M) ^ 2 = threshold γ M := by
  have hp := photon_gt hγ hM
  have h := factorization hγ.le hM hp
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul,
    mul_eq_zero_iff_right (sub_pos.mpr hp).ne', sub_eq_zero] at h
  exact h

theorem regular (hγ : -1 ≤ γ) (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (index γ M) (gradient γ M r) r ∧ ContinuousAt (gradient γ M) r := by
  have hp : 0 < r := by linarith
  have hl : 0 < 1 - 2 * M / r := sub_pos.mpr ((div_lt_one hp).mpr hr)
  have hu : 0 < 1 + 2 * γ * M / r := by
    rw [show 1 + 2 * γ * M / r = (r + 2 * γ * M) / r by field_simp]
    exact div_pos (numerator_pos hγ hM hr) hp
  have hi : 0 < index γ M r := zero_lt_one.trans_le (index_ge hγ hM hr)
  have hh := opticalIndex_radial_hasDerivAt γ M hp hl hu
  have hd : ContinuousAt (fun t => 1 - 2 * M / t) r :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id hp.ne')
  have hden := ((continuousAt_id.pow 2).mul (hd.pow 2)).mul hh.continuousAt
  have hpos : 0 < r ^ 2 * (1 - 2 * M / r) ^ 2 * index γ M r := by positivity
  exact ⟨hh, continuousAt_const.div hden hpos.ne'⟩

theorem gradient_eq (hM : 0 < M) (hr : 2 * M < r) (γ : ℝ) :
    gradient γ M r = (-(1 + γ) * M) / ((r - 2 * M) ^ 2 * index γ M r) := by
  have hp : 0 < r := by linarith
  unfold gradient opticalIndexRadialDeriv
  rw [show 1 - 2 * M / r = (r - 2 * M) / r by field_simp,
    show r ^ 2 * ((r - 2 * M) / r) ^ 2 = (r - 2 * M) ^ 2 by field_simp]

theorem slope_factor (hγ : -1 ≤ γ) (hM : 0 < M) (hr : 2 * M < r) :
    slope (index γ M) (gradient γ M) r * (index γ M r * (r - 2 * M) ^ 2) =
      (r - photon γ M) * (r + photon γ M + (γ - 3) * M) := by
  have hd := sub_pos.mpr hr
  have hn := zero_lt_one.trans_le (index_ge hγ hM hr)
  have h₁ : index γ M r * (index γ M r * (r - 2 * M) ^ 2) =
      (r + 2 * γ * M) * (r - 2 * M) := by
    rw [← mul_assoc, ← sq, index_sq hγ hM hr, sq (r - 2 * M), ← mul_assoc, div_mul_cancel₀ _ hd.ne']
  have h₂ : gradient γ M r * (index γ M r * (r - 2 * M) ^ 2) = -(1 + γ) * M := by
    rw [gradient_eq hM hr, mul_comm (index γ M r), div_mul_cancel₀ _ (mul_pos (sq_pos_of_pos hd) hn).ne']
  rw [slope, add_mul, h₁, mul_assoc r, h₂]
  linear_combination photon_eq hγ M

private theorem exterior_bounds {c : ℝ} (hγ : -1 ≤ γ) (hM : 0 < M)
    (hc : photon γ M < c) (hr : c ≤ r) :
    let A := 1 + 2 * (1 + γ) * M / (c - 2 * M)
    let d := (c - photon γ M) / (A * c)
    (d ≤ index γ M r ∧ index γ M r ≤ A) ∧
    (d ≤ slope (index γ M) (gradient γ M) r ∧ slope (index γ M) (gradient γ M) r ≤ A) := by
  intro A d
  have hp := (photon_bounds hγ hM).1
  have hcp : 0 < c := by linarith
  have hrp : 0 < r := by linarith
  have hrr : 2 * M < r := by linarith
  have hc' : 0 < c - 2 * M := by linarith
  have hx : 0 ≤ 1 + γ := by linarith
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have ha' := zero_lt_one.trans_le ha
  have hd : 0 < d := div_pos (sub_pos.mpr hc) (by positivity)
  have hd₁ : d ≤ 1 := (div_le_one (by positivity : 0 < A * c)).mpr
    (by linarith [le_mul_of_one_le_left hcp.le ha])
  have hn := index_ge hγ hM hrr
  have hn' : index γ M r ≤ A := by
    have hu : index γ M r ^ 2 ≤ A := by
      rw [index_sq hγ hM hrr,
        show (r + 2 * γ * M) / (r - 2 * M) = 1 + 2 * (1 + γ) * M / (r - 2 * M) by
          have := sub_pos.mpr hrr
          field_simp
          ring]
      unfold A
      linarith [div_le_div_of_nonneg_left (show 0 ≤ 2 * (1 + γ) * M by positivity)
        hc' (show c - 2 * M ≤ r - 2 * M by linarith)]
    nlinarith
  have he : A * d * r ≤ r - photon γ M := by
    apply le_of_mul_le_mul_right _ hcp
    have hh : d * (A * c) = c - photon γ M := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ photon γ M by linarith) (sub_nonneg.mpr hr),
      congrArg (· * r) hh]
  have hv : 0 < index γ M r * (r - 2 * M) ^ 2 := mul_pos (by linarith)
    (sq_pos_of_pos (sub_pos.mpr hrr))
  refine ⟨⟨hd₁.trans hn, hn'⟩, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hv
    rw [slope_factor hγ hM hrr]
    have hs : r - 2 * M ≤ r + photon γ M + (γ - 3) * M := by nlinarith [mul_nonneg hx hM.le]
    have hh : 0 ≤ r - 2 * M := by linarith
    have hz : (r - 2 * M) ^ 2 ≤ r * (r + photon γ M + (γ - 3) * M) := by
      rw [sq]
      exact mul_le_mul (by linarith) hs hh hrp.le
    calc
      d * (index γ M r * (r - 2 * M) ^ 2) ≤ d * (A * (r * (r + photon γ M + (γ - 3) * M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hn' hz (sq_nonneg _) ha'.le) hd.le
      _ = A * d * r * (r + photon γ M + (γ - 3) * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he (hh.trans hs)
  · have hg : gradient γ M r ≤ 0 := by
      rw [gradient_eq hM hrr]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hx) hM.le) (mul_nonneg (sq_nonneg _) (by linarith))
    unfold slope
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hrp.le hg)).trans hn'

private theorem choose_cut (hγ : -1 ≤ γ) (hM : 0 < M) (hb : 0 < b)
    (h : threshold γ M < b ^ 2) :
    ∃ c, photon γ M < c ∧ opticalRadius (index γ M) c < b := by
  rcases hγ.eq_or_lt with hγ | hγ
  · subst γ
    have hp : photon (-1) M = 2 * M := by norm_num [photon]; ring
    rw [threshold, hp] at h
    have hh : 2 * M < b := by nlinarith
    let c := (2 * M + b) / 2
    have hc : 2 * M < c := by unfold c; linarith
    have hn : index (-1) M c = 1 := by
      have hh' := index_sq (le_refl (-1 : ℝ)) hM hc
      rw [show c + 2 * (-1) * M = c - 2 * M by ring, div_self (sub_pos.mpr hc).ne'] at hh'
      nlinarith [index_ge (le_refl (-1 : ℝ)) hM hc]
    refine ⟨c, hp.trans_lt hc, ?_⟩
    rw [opticalRadius, hn, mul_one]
    unfold c
    linarith
  · exact exterior_cut hb ((critical_sq hγ hM).trans_lt h)
      (regular hγ.le hM (photon_gt hγ hM)).1.continuousAt

theorem supercritical (hγ : -1 ≤ γ) (hM : 0 < M) (hb : 0 < b)
    (h : threshold γ M < b ^ 2) :
    ∃ E : Outer (index γ M) (gradient γ M) b, photon γ M < E.cut := by
  obtain ⟨c, hc, hcb⟩ := choose_cut hγ hM hb h
  have hp := (photon_bounds hγ hM).1
  have hr := hp.trans_lt hc
  have hc' : 0 < c := by linarith
  have hx : 0 ≤ 1 + γ := by linarith
  have hy : 0 < c - 2 * M := sub_pos.mpr hr
  let A := 1 + 2 * (1 + γ) * M / (c - 2 * M)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨⟨c, (c - photon γ M) / (A * c), A, hb, hc',
    div_pos (sub_pos.mpr hc) (by positivity), ?_, ?_, ?_, ?_, hcb⟩, hc⟩
  · exact fun _ ht => (regular hγ hM (hr.trans_le ht)).1
  · exact fun _ ht => (regular hγ hM (hr.trans_le ht)).2.continuousWithinAt
  · exact fun _ ht => (exterior_bounds hγ hM hc ht).1
  · exact fun _ ht => (exterior_bounds hγ hM hc ht).2

private theorem critical_bound (hγ : -1 < γ) (hM : 0 < M) (hr : 2 * M < r) :
    let k := M * (1 + γ) / (5 + γ)
    k ^ 2 * 1 ^ 2 * (opticalRadius (index γ M) r ^ 2 - threshold γ M) ≤
      (r - photon γ M) ^ 2 * opticalRadius (index γ M) r ^ 2 := by
  intro k
  let N := r + 2 * γ * M
  have hn : 0 < N := numerator_pos hγ.le hM hr
  have hx : 0 < 1 + γ := by linarith
  have hy : 0 < 5 + γ := by linarith
  have hp := photon_gt hγ hM
  have hk : 0 < k := div_pos (by positivity) hy
  have hk₁ : k ≤ M := (div_le_iff₀ hy).mpr (by nlinarith)
  have hn' : 2 * (1 + γ) * M ≤ N := by unfold N; linarith
  have h₁ : (1 + γ) * (N + 2 * photon γ M) ≤ (5 + γ) * N := by
    linarith [mul_lt_mul_of_pos_left (photon_bounds hγ.le hM).2 hx]
  have h₂ : k * (N + 2 * photon γ M) ≤ M * N := by
    unfold k
    rw [div_mul_eq_mul_div₀, div_le_iff₀ hy]
    linarith [mul_le_mul_of_nonneg_left h₁ hM.le]
  have hh : k ^ 2 * (N + 2 * photon γ M) ≤ r ^ 2 * N := by
    rw [sq k, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ hk.le).trans (by
      nlinarith [mul_le_mul_of_nonneg_right (show k * M ≤ r ^ 2 by nlinarith) hn.le])
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hr)
  rw [one_pow, mul_one, mul_assoc, factorization hγ.le hM hr, mul_assoc ((r - photon γ M) ^ 2),
    optical_cubic hγ.le hM hr, mul_left_comm (k ^ 2)]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem scattering_iff (hγ : -1 ≤ γ) (hM : 0 < M) (hb : 0 < b) :
    Nonempty (Escape (index γ M) (gradient γ M) (2 * M) b) ↔ threshold γ M < b ^ 2 := by
  constructor
  · rintro ⟨P⟩
    obtain ⟨s, hs⟩ := P.reaches_barrier
    have hr : 2 * M < P.r s := P.exterior s
    have hp := (photon_bounds hγ hM).1
    have hf := factorization hγ hM hr
    rw [hs] at hf
    have he : threshold γ M ≤ b ^ 2 := by
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hr)
      rw [hf]
      exact mul_nonneg (sq_nonneg _) (by linarith [numerator_pos hγ hM hr])
    rcases he.eq_or_lt with h | h
    · exfalso
      have hz (r : ℝ) (hr : 2 * M < r) (heq : opticalRadius (index γ M) r ^ 2 = b ^ 2) :
          r - photon γ M = 0 := by
        have h₁ := factorization hγ hM hr
        rw [heq, h, sub_self, zero_mul] at h₁
        have h₂ : 0 < r + 2 * γ * M + 2 * photon γ M := by linarith [numerator_pos hγ hM hr]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h₁.symm).resolve_right h₂.ne')
      rcases hγ.eq_or_lt with hg | hg
      · subst γ
        have h₁ : photon (-1) M = 2 * M := by norm_num [photon]; ring
        linarith [hz _ hr hs]
      have hx : 0 < 1 + γ := by linarith
      have hy : 0 < 5 + γ := by linarith
      apply P.critical_stop (Z := fun r => r - photon γ M) (dZ := fun _ => 1)
        (div_pos (mul_pos hM hx) hy)
      · exact fun r _ => (hasDerivAt_id r).sub_const _
      · exact hz
      · filter_upwards [eventually_gt_atTop (photon γ M)] with r hr using sub_ne_zero.mpr hr.ne'
      · intro r hr
        rw [← h]
        exact critical_bound hg hM hr
    · exact h
  · intro h
    obtain ⟨E, hE⟩ := supercritical hγ hM hb h
    exact E.scattering_exists ((photon_bounds hγ hM).1.trans hE.le)

theorem normalized (γ M : ℝ) : Tendsto (index γ M) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => -M / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h₁ := (h.const_mul (2 * γ)).const_sub 1
  have h₂ := (h.const_mul 2).const_add 1
  have hi := (h₁.div h₂ (by norm_num)).sqrt
  simpa only [mul_zero, sub_zero, add_zero, div_one, Real.sqrt_one] using! hi

end Family

abbrev index (M : ℝ) := Family.index 1 M
abbrev gradient (M : ℝ) := Family.gradient 1 M

def photon (M : ℝ) : ℝ := (1 + √5) * M
def threshold (M : ℝ) : ℝ := (22 + 10 * √5) * M ^ 2

variable {M b r : ℝ}

theorem photon_eq (M : ℝ) : Family.photon 1 M = photon M := by
  have h : √((1 + 1) * (9 + 1)) = 2 * √5 := by
    rw [show ((1 : ℝ) + 1) * (9 + 1) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  unfold Family.photon photon
  rw [h]
  ring

theorem threshold_eq (M : ℝ) : Family.threshold 1 M = threshold M := by
  rw [Family.threshold, photon_eq, threshold, photon]
  linear_combination 3 * M ^ 2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))

theorem index_sq (hM : 0 < M) (hr : 2 * M < r) :
    index M r ^ 2 = (r + 2 * M) / (r - 2 * M) := by
  simpa only [mul_one] using Family.index_sq (by norm_num : (-1 : ℝ) ≤ 1) hM hr

theorem index_ge (hM : 0 < M) (hr : 2 * M < r) : 1 ≤ index M r :=
  Family.index_ge (by norm_num) hM hr

theorem supercritical (hM : 0 < M) (hb : 0 < b) (h : threshold M < b ^ 2) :
    ∃ E : Outer (index M) (gradient M) b, photon M < E.cut := by
  rw [← photon_eq]
  exact Family.supercritical (by norm_num : (-1 : ℝ) ≤ 1) hM hb ((threshold_eq M).trans_lt h)

theorem scattering_iff (hM : 0 < M) (hb : 0 < b) :
    Nonempty (Escape (index M) (gradient M) (2 * M) b) ↔ threshold M < b ^ 2 := by
  rw [← threshold_eq]
  exact Family.scattering_iff (by norm_num) hM hb

theorem scalar_scattering_iff (hM : 0 < M) (hb : 0 < b) :
    Nonempty (Escape (Family.index 0 M) (Family.gradient 0 M) (2 * M) b) ↔
      27 * M ^ 2 < b ^ 2 := by
  have h₉ : √9 = (3 : ℝ) := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have he : Family.photon 0 M = 3 * M := by norm_num [Family.photon, h₉]; ring
  have hh := Family.scattering_iff (by norm_num : (-1 : ℝ) ≤ 0) hM hb
  rw [Family.threshold, he, show 3 * (3 * M) ^ 2 + 4 * 0 * M * (3 * M) = 27 * M ^ 2 by ring] at hh
  exact hh

end SeedCore.V5.B5Bend.PPN
