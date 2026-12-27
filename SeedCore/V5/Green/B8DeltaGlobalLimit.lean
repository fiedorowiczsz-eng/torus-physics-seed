import SeedCore.V5.Green.B8DeltaNewtonLimit
import SeedCore.V5.Green.B8DeltaRadialBound
import SeedCore.V5.Green.B8DeltaCoulomb

/-!
The uniform limit of the physical inverse on the entire growing cube.
Both tails are controlled independently of the box and of the mesh.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Metric Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h R B C : ℝ} {f : R3 → ℝ}

/-- The chosen representative minimizes each coordinate distance to the
origin among its translates by a full period, allowing ties for even periods. -/
theorem grid_coord_half_period (hh : 0 < h) (p : Cube k) (a : Fin 3) :
    2 * |grid h p a| ≤ ((k : ℝ) + 1) * h := by
  have he : (k : ℝ) ≤ 2 * (↑(k / 2) : ℝ) + 1 :=
    by exact_mod_cast (show k ≤ 2 * (k / 2) + 1 by omega)
  have hu : |grid h p a| ≤ ((k : ℝ) - ↑(k / 2)) * h := by
    have hr := grid_coord_range hh p a
    exact abs_le.mpr ⟨(neg_le_neg (grid_end_le k hh)).trans hr.1, hr.2⟩
  linarith [mul_le_mul_of_nonneg_right he hh.le]

theorem grid_displacement_control (hh : 0 < h) (p i : Cube k) :
    ‖grid h p‖ ≤ 2 * (‖grid h i‖ + ‖grid h (displacement p i)‖) := by
  obtain ⟨a, ha⟩ := exists_large_coord (grid h p)
  let d := displacement p i
  have hd : p - center k + d = i := by unfold d displacement; abel
  have he := grid_shift_cases h p d a
  dsimp only at he
  rw [hd] at he
  have h₁ := PiLp.norm_apply_le (grid h i) a
  have h₂ := PiLp.norm_apply_le (grid h d) a
  have h₃ := grid_coord_half_period hh p a
  rw [Real.norm_eq_abs, abs_le] at h₁ h₂
  have h₄ := le_abs_self (grid h p a)
  have h₅ := neg_le_abs (grid h p a)
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change |grid h p a| ≤ ‖grid h i‖ + ‖grid h d‖
  rw [abs_le]
  rcases he with he | he | he <;> constructor <;> linarith

theorem meshNewton_displacement_eq (hh : 0 < h) (p : Cube k) (f : R3 → ℝ) :
    meshNewton k h f p =
      (∑ i, scaledGreen h (displacement p i) * f (grid h i)) * h ^ 3 := by
  rw [meshNewton_eq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaledGreen, pointGreen_displacement, chargeGreen]
  field_simp

theorem meshNewton_far (hh : 0 < h) (hh1 : h ≤ 1) (hB : 0 ≤ B)
    (hs : ∀ y, B ≤ ‖y‖ → f y = 0) (hb : ∀ y, ‖f y‖ ≤ C) (hr : 0 < R)
    {p : Cube k} (hp : 2 * (B + R) ≤ ‖grid h p‖) :
    |meshNewton k h f p| ≤ (2 * B + 3) ^ 3 * (greenConstant / R * C) := by
  have hc := (norm_nonneg _).trans (hb 0)
  have hg := greenConstant_pos
  rw [meshNewton_displacement_eq hh, abs_mul, abs_of_pos (pow_pos hh 3), ← Real.norm_eq_abs]
  refine norm_grid_sum_le hh hh1 hB (fun i hi ↦ by rw [hs _ hi, mul_zero]) (by positivity) ?_
  intro i
  by_cases hi : B ≤ ‖grid h i‖
  · rw [hs _ hi, mul_zero, norm_zero]
    positivity
  have hd : R ≤ ‖grid h (displacement p i)‖ + 2 * h := by
    linarith [grid_displacement_control hh p i]
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul ?_ (hb _) (norm_nonneg _) (by positivity)
  rw [le_div_iff₀ hr]
  exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans (scaledGreen_radial_bound hh _)

variable {α : Type*} {l : Filter α} {K : α → ℕ} {d : α → ℝ}

/-- Uniform over all observation sites of the expanding torus, including
the seams and all sites inside the support of the charge density. -/
theorem meshNewton_global_uniform (hh : Tendsto d l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (K j : ℝ) * d j) l atTop)
    (hf : Continuous f) (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ i : Cube (K j),
      |meshNewton (K j) (d j) f i - newton f (grid (d j) i)| < ε := by
  obtain ⟨B, hB, hs⟩ := compact_test_bound hc
  obtain ⟨C, hb⟩ := hc.exists_bound_of_continuous hf
  have ht := tendsto_id (x := (atTop : Filter ℝ))
  have h₁ : ∀ᶠ R : ℝ in atTop, (2 * B + 3) ^ 3 * (greenConstant / R * C) < ε / 2 := by
    have he := ((ht.const_div_atTop greenConstant).mul_const C).const_mul ((2 * B + 3) ^ 3)
    rw [zero_mul, mul_zero] at he
    exact he.eventually (gt_mem_nhds (half_pos hε))
  have h₂ : ∀ᶠ R : ℝ in atTop, ((∫ y, ‖f y‖) / (2 * π)) / R < ε / 2 :=
    (ht.const_div_atTop _).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨R, hr, h₁', h₂'⟩ := ((eventually_ge_atTop (2 * B)).and (h₁.and h₂)).exists
  have hr' : 0 < R := by linarith
  have hu := meshNewton_uniform hh hL hf hc (isCompact_closedBall (0 : R3) (2 * (B + R))) hε
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    (hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos), hu] with j hj hj1 hu'
  intro i
  by_cases hi : 2 * (B + R) ≤ ‖grid (d j) i‖
  · have hm := meshNewton_far hj hj1 hB.le hs hb hr' hi
    have hn := newton_far hf hc hs hr' hr (x := grid (d j) i) (by linarith)
    exact (abs_sub _ _).trans_lt ((add_lt_add (hm.trans_lt h₁') (hn.trans_lt h₂')).trans_eq
      (add_halves ε))
  · apply hu' i
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_ge hi

end SeedCore.V5.B8Delta
