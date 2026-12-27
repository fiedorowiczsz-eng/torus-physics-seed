import SeedCore.V5.Green.B8DeltaPlacedCell

/-!
Physical units for both interpolation conventions. On grids of matching
parity the originally chosen interpolation agrees exactly, with no
change of the cube or of the error norm.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {d : Fin 2} {h L : ℝ} {x : R3}

theorem sample_cell_dilation (hh : 0 < h) (i : Cube k) :
    h • x + h • sampleShift d ∈ cell h i ↔ x + (1 : ℝ) • sampleShift d ∈ cell 1 i := by
  rw [← smul_add, one_smul, mem_cell, mem_cell]
  have he (a : Fin 3) : h * grid 1 i a + h = h * (grid 1 i a + 1) := by
    rw [mul_add, mul_one]
  simp only [PiLp.smul_apply, smul_eq_mul, he, grid_rescale h i, mul_le_mul_iff_right₀ hh,
    mul_lt_mul_iff_right₀ hh]

theorem placedDomain_dilation (hh : 0 < h) :
    h • x ∈ placedDomain d k h ↔ x ∈ placedDomain d k 1 :=
  exists_congr fun i ↦ sample_cell_dilation hh i

theorem placedKernel_dilation (hh : 0 < h) (hx : x ∈ placedDomain d k 1) :
    placedKernel d k h (h • x) = placedKernel d k 1 x / h := by
  obtain ⟨i, hi⟩ := hx
  have he := (sample_cell_dilation hh i).mpr hi
  rw [placedKernel, placedKernel, cellPotential, cellPotential, cellField_eq hh _ he,
    cellField_eq one_pos _ hi, scaledGreen, scaledGreen, div_one]

theorem physicalKernel_mesh (hh : 0 < h) (k : ℕ) (x : R3) :
    physicalKernel (width k * h) (h • x) = physicalKernel (width k) x / h := by
  have hp := width_pos k
  rw [physicalKernel, physicalKernel, smul_smul,
    show (width k * h)⁻¹ * h = (width k)⁻¹ by field_simp, div_div]

theorem placedError_dilation (hh : 0 < h) (d : Fin 2) (k : ℕ) (x : R3) :
    placedError d k h (h • x) = placedError d k 1 x / h := by
  by_cases hx : x ∈ placedDomain d k 1
  · rw [placedError, placedError, Set.indicator_of_mem ((placedDomain_dilation hh).mpr hx),
      Set.indicator_of_mem hx, Pi.sub_apply, Pi.sub_apply, placedKernel_dilation hh hx,
      physicalKernel_mesh hh, mul_one, sub_div]
  · rw [placedError, placedError, Set.indicator_of_notMem (mt (placedDomain_dilation hh).mp hx),
      Set.indicator_of_notMem hx, zero_div]

theorem placedDistance_dilation (hh : 0 < h) (d : Fin 2) (k : ℕ) :
    placedDistance d k h = √h * placedDistance d k 1 := by
  rw [placedDistance, placedDistance, ← Real.sqrt_mul hh.le]
  congr 1
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x ↦ ‖placedError d k h x‖ ^ 2) h (hR := hh.le)
  rw [show Module.finrank ℝ R3 = 3 by simp [R3]] at he
  calc
    _ = h ^ 3 • ∫ y, ‖placedError d k h (h • y)‖ ^ 2 := by
      rw [he, smul_inv_smul₀ (by positivity)]
    _ = _ := by
      rw [← integral_smul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [smul_eq_mul, placedError_dilation hh, norm_div, Real.norm_eq_abs h, abs_of_pos hh, div_pow]
      field_simp

theorem periodOffset_parity (d : Fin 2) (n : ℕ) (h : ℝ) :
    periodOffset (parityIndex d n) h (width (parityIndex d n) * h) = -(h • sampleShift d) := by
  ext a
  have he := parity_periodOffset d n a
  change (↑(parityIndex d n / 2) : ℝ) * 1 - width (parityIndex d n) / 2 = -parityShift d at he
  rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, sampleShift_apply, ← mul_neg, ← he]
  change (↑(parityIndex d n / 2) : ℝ) * h - width (parityIndex d n) * h / 2 = _
  ring

theorem placedDomain_parity (hh : 0 < h) (d : Fin 2) (n : ℕ) :
    placedDomain d (parityIndex d n) h = periodCell (width (parityIndex d n) * h) := by
  ext y
  rw [mem_placedDomain hh, periodOffset_parity, add_neg_cancel_right]

theorem placedKernel_parity (d : Fin 2) (n : ℕ) (h : ℝ) :
    placedKernel d (parityIndex d n) h =
      torusGridKernel (width (parityIndex d n) * h) (parityIndex d n) := by
  funext y
  have he : periodMesh (width (parityIndex d n) * h) (parityIndex d n) = h :=
    periodMesh_full _ _
  rw [placedKernel, cellPotential, torusGridKernel, periodField, he, periodOffset_parity, sub_neg_eq_add]

theorem placedDistance_parity (hh : 0 < h) (d : Fin 2) (n : ℕ) :
    placedDistance d (parityIndex d n) h =
      torusKernelError (width (parityIndex d n) * h) (parityIndex d n) := by
  let k := parityIndex d n
  let L := width k * h
  have hp : 0 < L := mul_pos (width_pos k) hh
  rw [placedDistance, torusKernelError]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := periodCell L)
    (f := fun x ↦ ‖placedError d (parityIndex d n) h x‖ ^ 2) (by
      intro y hy
      rw [placedError, placedDomain_parity hh, Set.indicator_of_notMem hy, norm_zero,
        zero_pow (by decide : 2 ≠ 0)])]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L), physicalKernel_ae hp] with y hy he
  rw [placedError, placedDomain_parity hh, Set.indicator_of_mem hy, Pi.sub_apply,
    placedKernel_parity]
  change ‖torusGridKernel L k y - physicalKernel L y‖ ^ 2 = _
  rw [he]

end SeedCore.V5.B8Delta
