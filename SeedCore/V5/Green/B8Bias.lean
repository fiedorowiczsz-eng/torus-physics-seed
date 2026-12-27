import SeedCore.V5.Green.B8Operators

/-!
Mode-by-mode convergence alone would be insufficient. The uniform symbol
bound provides a summable majorant by Parseval. The leading operator is
bounded below on mean-zero data and the next-order error is not uniform
on the unit sphere of sources.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Multiplier

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)
open B8Green MeasureTheory UnitAddTorus Filter Topology Real

local instance measure_B8Bias : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Bias : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem scaled_square (N : ℕ) (u : KernelSpace) :
    HasSum (fun k => |scaledGap N k - bias k|^2 * ‖F u k‖ ^ 2)
      (‖normalized N u - leading u‖^2) := by
  have hh := parseval ((normalized N - leading) u)
  rw [← sub_apply (normalized N) leading]
  simpa only [remainder N u,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    using hh

theorem strong (u : KernelSpace) :
    Tendsto (fun N => normalized N u) atTop (𝓝 (leading u)) := by
  let d := fun N k => |scaledGap N k - bias k|^2 * ‖F u k‖ ^ 2
  have hb : Summable (fun k => (nyquistConstant + 1/12)^2 * ‖F u k‖ ^ 2) :=
    (parseval u).summable.mul_left _
  have hx (k) : Tendsto (fun N => d N k) atTop (𝓝 0) := by
    simpa only [d,abs_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using
      (((weak_symbol k).abs.pow 2).mul_const (‖F u k‖ ^ 2))
  have ho (N : ℕ) (k : Wave) :
      ‖d N k‖ ≤ (nyquistConstant + 1/12)^2 * ‖F u k‖ ^ 2 := by
    dsimp only [d]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (scaled_bound N k) (bias_abs k))) 2) (sq_nonneg _)
  have he : Tendsto (fun N => ‖normalized N u - leading u‖^2) atTop (𝓝 0) := by
    have hh := tendsto_tsum_of_dominated_convergence (f := d) (g := fun _ => 0)
      hb hx (Eventually.of_forall ho)
    simp only [tsum_zero] at hh
    exact hh.congr fun N => (scaled_square N u).tsum_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using he.sqrt

theorem leading_norm : ‖leading‖ = 1/12 := by
  refine le_antisymm (leading_spec.bound (by norm_num) bias_abs) ?_
  have h := leading_spec.below (axial 1)
  rwa [axial_bias (by norm_num),abs_of_pos (by norm_num : (0:ℝ) < 1 / 12)] at h

theorem leading_gap (u : KernelSpace) (hu : F u 0 = 0) :
    1/36 * ‖u‖ ≤ ‖leading u‖ := by
  have hh : ‖F u‖ ≤ 36 * ‖F (leading u)‖ := by
    apply mono (by norm_num)
    intro k
    rw [leading_spec,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hk : k = 0
    · simp [hk,hu]
    have hb := (bias_bounds hk).1.trans (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (F u k))]
  rw [F.norm_map,F.norm_map] at hh
  linarith

theorem sharp_limit (u : KernelSpace) :
    Tendsto (fun N => ‖projected N u - continuum u‖ / spacing N ^ 2)
      atTop (𝓝 ‖leading u‖) := by
  apply (strong u).norm.congr
  intro N
  rw [normalized_eq,smul_apply,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),sub_apply,div_eq_inv_mul]

theorem exact_second_order (u : KernelSpace) (hu : F u 0 = 0) (hn : u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ 1/36 * ‖u‖ ≤ c ∧ c ≤ 1/12 * ‖u‖ ∧
      Tendsto (fun N => ‖projected N u - continuum u‖ / spacing N ^ 2) atTop (𝓝 c) := by
  have he := leading_gap u hu
  exact ⟨_,lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr hn)) he,he,
    by rw [← leading_norm]; exact leading.le_opNorm u,sharp_limit u⟩

end SeedCore.V5.B8Multiplier
