import SeedCore.V5.Green.B8DeltaTorusVolume

/-!
A smooth shell of charges and the potential of the difference of two
consecutive shells. Their dilation laws keep every constant independent
of both the number of grid sites and the physical period.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter InnerProductSpace Laplacian Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R : ℝ} {a x : R3} {f : R3 → ℝ} {n : ℕ}

def annulusKernel (R : ℝ) : R3 → ℝ := outerKernel R - outerKernel (2 * R)

theorem annulusKernel_contDiff (hR : 0 < R) : ContDiff ℝ 4 (annulusKernel R) :=
  (outerKernel_contDiff hR).sub (outerKernel_contDiff (by positivity))

theorem annulusKernel_zero (hR : 0 < R) (hx : 4 * R ≤ ‖x‖) : annulusKernel R x = 0 := by
  rw [annulusKernel, Pi.sub_apply, outerKernel, outerKernel, cutoff_zero hR (by linarith),
    cutoff_zero (by positivity) (by linarith : 2 * (2 * R) ≤ ‖x‖), sub_self]

theorem annulusKernel_compact (hR : 0 < R) : HasCompactSupport (annulusKernel R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (4 * R))
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h ↦ hy (annulusKernel_zero hR h.le)

theorem annulusKernel_laplacian (hR : 0 < R) (x : R3) :
    -(Δ (annulusKernel R) x) = shellSource (2 * R) x - shellSource R x := by
  have hd : ContDiff ℝ 2 (outerKernel R) := (outerKernel_contDiff hR).of_le (by norm_num)
  have he : ContDiff ℝ 2 (outerKernel (2 * R)) :=
    (outerKernel_contDiff (by positivity)).of_le (by norm_num)
  rw [annulusKernel, hd.contDiffAt.laplacian_sub he.contDiffAt, neg_sub]
  rfl

theorem outerKernel_scale (hR : 0 < R) (d : ℝ) (x : R3) :
    outerKernel (d * R) x = R⁻¹ * outerKernel d (R⁻¹ • x) := by
  have hg : green (R⁻¹ • x) = R * green x := by
    rw [green, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), green]
    simp only [one_div, mul_inv, inv_inv]
    ring
  have hc : cutoff (d * R) x = cutoff d (R⁻¹ • x) := by
    rw [cutoff, cutoff, smul_smul, mul_inv]
  rw [outerKernel, outerKernel, hc, hg]
  field_simp

theorem annulusKernel_scale (hR : 0 < R) :
    annulusKernel R = fun x ↦ R⁻¹ • annulusKernel 1 (R⁻¹ • x) := by
  funext x
  have he := outerKernel_scale hR 1 x
  rw [one_mul] at he
  rw [annulusKernel, annulusKernel, Pi.sub_apply, Pi.sub_apply, he,
    outerKernel_scale hR 2, smul_eq_mul, mul_sub, mul_one]

theorem shellSource_scale (hR : 0 < R) :
    shellSource R = fun x ↦ (R⁻¹ ^ 3) • shellSource 1 (R⁻¹ • x) := by
  have he : outerKernel R = R⁻¹ • (fun x ↦ outerKernel 1 (R⁻¹ • x)) := by
    funext x
    simpa only [one_mul, Pi.smul_apply, smul_eq_mul] using outerKernel_scale hR 1 x
  have hd : ContDiff ℝ 2 (outerKernel 1) := (outerKernel_contDiff one_pos).of_le (by norm_num)
  have hc : ContDiff ℝ 2 (fun x ↦ outerKernel 1 (R⁻¹ • x)) := hd.comp (by fun_prop)
  funext x
  unfold shellSource
  rw [he, laplacian_smul R⁻¹ hc.contDiffAt, laplacian_dilation hd, smul_eq_mul, smul_eq_mul]
  ring

theorem derivative_scaled_bound {M : ℝ} {p : ℕ} (hR : 0 < R) (hf : ContDiff ℝ n f)
    (hb : ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤ M) (x : R3) :
    ‖iteratedFDeriv ℝ n (fun z ↦ (R⁻¹ ^ p) • f (R⁻¹ • z)) x‖ ≤ M / R ^ (p + n) := by
  have hd : ContDiff ℝ n (fun z ↦ f (R⁻¹ • z)) := hf.comp (by fun_prop)
  rw [iteratedFDeriv_const_smul_apply' hd.contDiffAt,
    iteratedFDeriv_comp_const_smul R⁻¹ hf, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R⁻¹ ^ p),
    abs_of_pos (by positivity : 0 < R⁻¹ ^ n)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _) (by positivity))
    (by positivity : 0 ≤ R⁻¹ ^ p)).trans_eq ?_
  rw [pow_add]
  ring

theorem annulusKernel_derivative {M : ℝ} (hR : 0 < R) (hn : n ≤ 4)
    (hb : ∀ y, ‖iteratedFDeriv ℝ n (annulusKernel 1) y‖ ≤ M) (a x : R3) :
    ‖iteratedFDeriv ℝ n (fun z ↦ annulusKernel R (z + a)) x‖ ≤ M / R ^ (1 + n) := by
  rw [iteratedFDeriv_comp_add_right, annulusKernel_scale hR]
  simpa only [pow_one] using derivative_scaled_bound (p := 1) hR
    ((annulusKernel_contDiff one_pos).of_le (by exact_mod_cast hn)) hb (x + a)

theorem shellSource_derivative {M : ℝ} (hR : 0 < R) (hn : n ≤ 4)
    (hb : ∀ y, ‖iteratedFDeriv ℝ n (shellSource 1) y‖ ≤ M) (a x : R3) :
    ‖iteratedFDeriv ℝ n (fun z ↦ shellSource R (z + a)) x‖ ≤ M / R ^ (3 + n) := by
  rw [iteratedFDeriv_comp_add_right, shellSource_scale hR]
  exact derivative_scaled_bound (p := 3) hR ((shellSource_four one_pos).of_le
    (by exact_mod_cast hn)) hb (x + a)

theorem compact_derivative_bounds (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ M₂ M₄ : ℝ, 0 ≤ M₂ ∧ 0 ≤ M₄ ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M₂) ∧ (∀ y, ‖iteratedFDeriv ℝ 4 f y‖ ≤ M₄) := by
  obtain ⟨M₂, h₂⟩ := (hc.iteratedFDeriv 2).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (by norm_num))
  obtain ⟨M₄, h₄₀, h₄⟩ := fourth_derivative_bound hf hc
  exact ⟨M₂, M₄, (norm_nonneg _).trans (h₂ 0), h₄₀, h₂, h₄⟩

end SeedCore.V5.B8Delta
