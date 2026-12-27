import SeedCore.V5.Green.B8DeltaSharpRate
import SeedCore.V5.Green.B8DeltaTorusScale
import SeedCore.V5.Green.B8DeltaTorusExpand
import SeedCore.V5.Green.B8DeltaInfiniteGreen

/-!
The error field is extended by zero off its fundamental cube. Changing
the unit of length dilates both kernels in exactly the same way. Hence
the entire L² error in units of √h depends only on the grid resolution.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {L s : ℝ} {k : ℕ} {x : R3}

def kernelErrorField (L : ℝ) (k : ℕ) := torusGridKernel L k - torusGreen L

theorem torusGridKernel_outside (hL : 0 < L) (k : ℕ) (hx : x ∉ periodCell L) :
    torusGridKernel L k x = 0 := by
  unfold torusGridKernel periodField cellField
  refine Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hi ↦ hx ?_) _
  simpa only [sub_add_cancel] using (translated_cell_period
    (periodMesh_pos hL k) (periodMesh_width L k)).mpr ⟨i, hi⟩

theorem kernelErrorField_outside (hL : 0 < L) (k : ℕ) (hx : x ∉ periodCell L) :
    kernelErrorField L k x = 0 := by
  rw [kernelErrorField, Pi.sub_apply, torusGridKernel_outside hL k hx, torusGreen_outside hL hx,
    sub_zero]

theorem kernelErrorField_memLp (hL : 0 < L) (k : ℕ) :
    MemLp (kernelErrorField L k) 2 volume := by
  have he : (periodCell L).indicator (kernelErrorField L k) = kernelErrorField L k := by
    funext y
    by_cases hy : y ∈ periodCell L
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy, kernelErrorField_outside hL k hy]
  rw [← he, memLp_indicator_iff_restrict (measurableSet_periodCell L).nullMeasurableSet]
  exact (memLp_torusGridKernel_all hL k 2).sub
    (memLp_torusGreen hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num))

theorem kernelErrorField_integral (hL : 0 < L) (k : ℕ) :
    (∫ y, ‖kernelErrorField L k y‖ ^ 2) = torusKernelError L k ^ 2 := by
  rw [torusKernelError, Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _))]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := periodCell L)
    (f := fun y ↦ ‖kernelErrorField L k y‖ ^ 2) ?_).symm
  intro y hy
  rw [kernelErrorField_outside hL k hy, norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem translated_cell_dilation (hs : 0 < s) (i : Cube k) :
    s • x - periodOffset k (periodMesh (s * L) k) (s * L) ∈ cell (periodMesh (s * L) k) i ↔
      x - periodOffset k (periodMesh L k) L ∈ cell (periodMesh L k) i := by
  have hm : periodMesh (s * L) k = s * periodMesh L k := by rw [periodMesh, periodMesh, mul_div_assoc]
  have he : s • x - periodOffset k (periodMesh (s * L) k) (s * L) =
      s • (x - periodOffset k (periodMesh L k) L) := by
    ext a
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, periodOffset, hm]
    ring
  rw [he, mem_cell, mem_cell, grid_period_scale, hm]
  simp only [PiLp.smul_apply, smul_eq_mul, ← mul_add, mul_le_mul_iff_right₀ hs,
    mul_lt_mul_iff_right₀ hs]

theorem torusGridKernel_dilation (hs : 0 < s) (L : ℝ) (k : ℕ) (x : R3) :
    torusGridKernel (s * L) k (s • x) = torusGridKernel L k x / s := by
  unfold torusGridKernel periodField cellField
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x - periodOffset k (periodMesh L k) L ∈ cell (periodMesh L k) i
  · rw [Set.indicator_of_mem ((translated_cell_dilation hs i).mpr hx),
      Set.indicator_of_mem hx, scaledGreen_period_scale]
  · rw [Set.indicator_of_notMem (mt (translated_cell_dilation hs i).mp hx),
      Set.indicator_of_notMem hx, zero_div]

theorem kernelErrorField_dilation (hL : 0 < L) (hs : 0 < s) (k : ℕ) :
    ∀ᵐ x ∂volume, kernelErrorField (s * L) k (s • x) = kernelErrorField L k x / s := by
  filter_upwards [(ae_restrict_iff' (measurableSet_periodCell L)).mp (periodCell_ae_interior L),
    volume.ae_ne (0 : R3)] with y hy hn
  by_cases hi : y ∈ periodCell L
  · simp only [kernelErrorField, Pi.sub_apply, torusGridKernel_dilation hs,
      torusGreen_dilation hL hs (hy hi) hn, sub_div]
  · have ho : s • y ∉ periodCell (s * L) := by
      intro he
      apply hi
      rw [mem_periodCell] at he ⊢
      simpa only [PiLp.smul_apply, smul_eq_mul, mul_div_assoc, ← mul_neg,
        mul_le_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs] using he
    rw [kernelErrorField_outside (mul_pos hs hL) k ho, kernelErrorField_outside hL k hi, zero_div]

theorem torusKernelError_dilation (hL : 0 < L) (hs : 0 < s) (k : ℕ) :
    torusKernelError (s * L) k = √s * torusKernelError L k := by
  have h₁ : 0 ≤ torusKernelError (s * L) k := Real.sqrt_nonneg _
  have h₂ : 0 ≤ torusKernelError L k := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ h₁ (mul_nonneg (Real.sqrt_nonneg _) h₂)).mp
  rw [mul_pow, Real.sq_sqrt hs.le, ← kernelErrorField_integral (mul_pos hs hL),
    ← kernelErrorField_integral hL]
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x ↦ ‖kernelErrorField (s * L) k x‖ ^ 2) s (hR := hs.le)
  rw [show Module.finrank ℝ R3 = 3 by simp [R3]] at he
  calc
    _ = s ^ 3 • ∫ y, ‖kernelErrorField (s * L) k (s • y)‖ ^ 2 := by
      rw [he, smul_inv_smul₀ (by positivity)]
    _ = _ := by
      rw [← integral_smul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [kernelErrorField_dilation hL hs k] with y hy
      rw [smul_eq_mul, hy, norm_div, Real.norm_eq_abs s, abs_of_pos hs, div_pow]
      field_simp

theorem torusKernelError_mesh_ratio (hL : 0 < L) (k : ℕ) :
    torusKernelError L k / √(periodMesh L k) = torusKernelError (width k) k := by
  have hh := periodMesh_pos hL k
  have he := torusKernelError_dilation (width_pos k) hh k
  rw [mul_comm (periodMesh L k), width, periodMesh_width] at he
  rw [he, mul_div_cancel_left₀ _ (by positivity), width]

end SeedCore.V5.B8Delta
