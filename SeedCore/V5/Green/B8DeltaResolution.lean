import SeedCore.V5.Green.B8DeltaTorusThreshold
import SeedCore.V5.Green.B8DeltaStrongLp

/-!
The second-order error estimate for the inverse on smooth densities
cannot be transferred to the whole point kernel in L². Its singular
cell alone forces an error of order at least the square root of the mesh.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Real Filter Asymptotics
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

variable {h R L : ℝ} {S : Set R3} {u v : R3 → ℝ}

theorem kernel_resolution_point (hh : 0 < h) {y : R3} (hy : y ∈ ball (0 : R3) (h / (96 * π)))
    (hn : y ≠ 0) (hu : |u y| ≤ 6 / h) (hv : green y ≤ 2 * v y) :
    (1 / 16 : ℝ) * green y ^ 2 ≤ (u y - v y) ^ 2 := by
  have he : 4 * (6 / h) ≤ green y := by
    have hr := (lt_div_iff₀ (by positivity : 0 < 96 * π)).mp (mem_ball_zero_iff.mp hy)
    rw [show 4 * (6 / h) = 24 / h by ring, green,
      div_le_div_iff₀ hh (by positivity)]
    linarith
  have ht : green y / 4 ≤ |u y - v y| := by
    linarith [le_abs_self (u y), neg_le_abs (u y - v y)]
  have hs := pow_le_pow_left₀ (div_nonneg (green_nonneg y) (by norm_num)) ht 2
  rw [sq_abs] at hs
  exact le_trans (le_of_eq (by ring)) hs

theorem kernel_resolution_integral (hh : 0 < h) (hs : ball (0 : R3) (h / (96 * π)) ⊆ S)
    (hu : ∀ y ∈ S, |u y| ≤ 6 / h)
    (hv : ∀ y ∈ ball (0 : R3) (h / (96 * π)), y ≠ 0 → green y ≤ 2 * v y)
    (hm : MemLp (u - v) 2 (volume.restrict S)) :
    h / (6144 * π ^ 2) ≤ ∫ y in S, ‖u y - v y‖ ^ 2 := by
  let r := h / (96 * π)
  have hr : 0 < r := by unfold r; positivity
  have hi : IntegrableOn (fun y ↦ (u y - v y) ^ 2) S volume := hm.integrable_sq
  have hg := ((memLp_green_ball_iff hr (p := 2) two_ne_zero ENNReal.ofNat_ne_top).mpr
    (by norm_num)).integrable_sq
  simp only [Real.norm_eq_abs, sq_abs]
  calc
    _ = ∫ y in ball (0 : R3) r, (1 / 16 : ℝ) * green y ^ 2 := by
      rw [integral_const_mul, integral_green_square_ball hr]
      unfold r
      field_simp
      ring
    _ ≤ ∫ y in ball (0 : R3) r, (u y - v y) ^ 2 := by
      refine integral_mono_ae (hg.const_mul _) (hi.mono_set hs) ?_
      filter_upwards [ae_restrict_mem (show MeasurableSet (ball (0 : R3) r) from
        measurableSet_ball), (volume.restrict (ball (0 : R3) r)).ae_ne (0 : R3)] with y hy hn
      exact kernel_resolution_point hh hy hn (hu y (hs hy)) (hv y hy hn)
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ ↦ sq_nonneg _) hs.eventuallySubset

theorem cellPotential_resolution (k : ℕ) (hh : 0 < h) (hr : h / (96 * π) ≤ R) :
    h / (6144 * π ^ 2) ≤ ∫ y in ball (0 : R3) R, ‖cellPotential k h y - green y‖ ^ 2 := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hg := (memLp_green_ball_iff hR (p := 2) two_ne_zero ENNReal.ofNat_ne_top).mpr (by norm_num)
  refine kernel_resolution_integral hh (ball_subset_ball hr) ?_
    (fun y _ _ ↦ by linarith [green_nonneg y]) (((memLp_cellPotential k h 2).restrict _).sub hg)
  intro y _
  by_cases he : ∃ i : Cube k, y ∈ cell h i
  · obtain ⟨i, hi⟩ := he
    rw [cellPotential, cellField_eq hh _ hi, scaledGreen, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (pointGreen_bound k i) hh.le
  · have hz : cellPotential k h y = 0 := by
      unfold cellPotential cellField
      exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
        (fun hi ↦ he ⟨i, hi⟩) _
    rw [hz, abs_zero]
    positivity

theorem torusGridKernel_resolution (hL : 0 < L) :
    ∀ᶠ k in atTop, periodMesh L k / (6144 * π ^ 2) ≤
      ∫ y in periodCell L, ‖torusGridKernel L k y - torusGreen L y‖ ^ 2 := by
  obtain ⟨R, hr, hs, hv⟩ := torusGreen_lower_near hL
  have ht := (periodMesh_tendsto L).div_const (96 * π)
  rw [zero_div] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hr)] with k hk
  have hh := periodMesh_pos hL k
  have hd : ball (0 : R3) (periodMesh L k / (96 * π)) ⊆ ball (0 : R3) R := ball_subset_ball hk
  refine kernel_resolution_integral hh (hd.trans hs) ?_ (fun y hy ↦ hv y (hd hy))
    ((memLp_torusGridKernel_all hL k 2).sub
      (memLp_torusGreen hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num)))
  intro y hy
  obtain ⟨i, _, he⟩ := periodField_node hL k hy
  rw [torusGridKernel, he, scaledGreen, abs_div, abs_of_pos hh]
  exact div_le_div_of_nonneg_right (pointGreen_bound k i) hh.le

def torusKernelError (L : ℝ) (k : ℕ) :=
  √(∫ y in periodCell L, ‖torusGridKernel L k y - torusGreen L y‖ ^ 2)

theorem torusKernelError_eq_dist (hL : 0 < L) (k : ℕ) :
    torusKernelError L k =
      dist ((memLp_torusGridKernel_all hL k 2).toLp (torusGridKernel L k))
        ((memLp_torusGreen hL (p := 2) two_ne_zero ENNReal.ofNat_ne_top (by norm_num)).toLp
          (torusGreen L)) := by
  have hm := (memLp_torusGridKernel_all hL k 2).sub
    (memLp_torusGreen hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num))
  rw [dist_eq_norm]
  change torusKernelError L k = ‖hm.toLp _‖
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, torusKernelError, Real.sqrt_eq_rpow, one_div (2 : ℝ)]
  simp only [Pi.sub_apply, Real.rpow_two]

theorem torusKernelError_not_first_order (hL : 0 < L) :
    ¬ torusKernelError L =O[atTop] periodMesh L := by
  intro he
  obtain ⟨C, hC⟩ := he.bound
  have ht := (periodMesh_tendsto L).const_mul (C ^ 2)
  rw [mul_zero] at ht
  have hb : 1 / (6144 * π ^ 2) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
    filter_upwards [torusGridKernel_resolution hL, hC] with k hk hc
    have hh := periodMesh_pos hL k
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh,
      abs_of_nonneg (show 0 ≤ torusKernelError L k from sqrt_nonneg _)] at hc
    have hu := pow_le_pow_left₀ (show 0 ≤ torusKernelError L k from sqrt_nonneg _) hc 2
    rw [torusKernelError, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)), mul_pow] at hu
    change 1 / (6144 * π ^ 2) ≤ C ^ 2 * periodMesh L k
    apply (mul_le_mul_iff_left₀ hh).mp
    convert hk.trans hu using 1 <;> ring
  exact (by positivity : 0 < 1 / (6144 * π ^ 2)).not_ge hb

theorem torusKernelError_not_second_order (hL : 0 < L) :
    ¬ torusKernelError L =O[atTop] (fun k ↦ periodMesh L k ^ 2) := by
  intro he
  apply torusKernelError_not_first_order hL
  refine he.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [(periodMesh_tendsto L).eventually (ge_mem_nhds one_pos)] with k hk
  change periodMesh L k ≤ 1 at hk
  have hh := periodMesh_pos hL k
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, abs_of_nonneg (sq_nonneg (periodMesh L k))]
  nlinarith

end SeedCore.V5.B8Delta
