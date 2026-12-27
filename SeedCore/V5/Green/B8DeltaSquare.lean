import SeedCore.V5.Green.B8DeltaMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
The difference between the regularized and singular kernels belongs to L²
on all of three-space. Its squared L² norm is exactly linear in ε.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

def squarePrimitive (r : ℝ) : ℝ := 2 * (r - √(r ^ 2 + 1)) - arctan r

theorem squarePrimitive_hasDerivAt (r : ℝ) :
    HasDerivAt squarePrimitive ((1 - r / √(r ^ 2 + 1)) ^ 2) r := by
  have hs : 0 < r ^ 2 + 1 := by positivity
  have hd := (((hasDerivAt_id' r).fun_pow 2).add_const 1).sqrt hs.ne'
  unfold squarePrimitive
  convert (((hasDerivAt_id' r).sub hd).const_mul 2).sub (hasDerivAt_arctan r) using 1
  norm_num
  have hsq := sq_sqrt hs.le
  rw [show 1 + r ^ 2 = (√(r ^ 2 + 1)) ^ 2 by rw [hsq, add_comm]]
  field_simp
  nlinarith

theorem squarePrimitive_tendsto : Tendsto squarePrimitive atTop (𝓝 (-(π / 2))) := by
  have hu : Tendsto (fun r : ℝ ↦ r + √(r ^ 2 + 1)) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right (sqrt_nonneg _)) tendsto_id
  have hv : Tendsto (fun r : ℝ ↦ r - √(r ^ 2 + 1)) atTop (𝓝 0) := by
    refine (hu.const_div_atTop (-1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [div_eq_iff (by positivity)]
    nlinarith [sq_sqrt (by positivity : 0 ≤ r ^ 2 + 1)]
  have he := (hv.const_mul 2).sub (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  rw [mul_zero, zero_sub] at he
  exact he

theorem integral_greenReg_one_square :
    (∫ x, (greenReg 1 x - green x) ^ 2) = (2 - π / 2) / (4 * π) := by
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (g := squarePrimitive) (g' := fun r ↦ (1 - r / √(r ^ 2 + 1)) ^ 2)
    (fun r _ ↦ squarePrimitive_hasDerivAt r) (fun _ _ ↦ sq_nonneg _) squarePrimitive_tendsto
  let f := fun r : ℝ ↦ (1 / (4 * π * √(r ^ 2 + 1)) - 1 / (4 * π * r)) ^ 2
  have hf : EqOn (fun r ↦ r ^ 2 * f r)
      (fun r ↦ (1 / (4 * π) ^ 2) * (1 - r / √(r ^ 2 + 1)) ^ 2) (Ioi 0) := by
    intro r hr
    change 0 < r at hr
    unfold f
    field_simp
    ring
  change (∫ x : R3, (1 / (4 * π * √(‖x‖ ^ 2 + (1 : ℝ) ^ 2)) - 1 / (4 * π * ‖x‖)) ^ 2) = _
  rw [one_pow, integral_radial f, setIntegral_congr_fun measurableSet_Ioi hf, integral_const_mul, he]
  norm_num [squarePrimitive]
  field_simp
  ring

theorem greenReg_scaling {ε : ℝ} (hε : 0 < ε) (x : R3) :
    greenReg ε (ε • x) = greenReg 1 x / ε := by
  unfold greenReg
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
    show (ε * ‖x‖) ^ 2 + ε ^ 2 = ε ^ 2 * (‖x‖ ^ 2 + 1 ^ 2) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hε.le]
  ring

theorem green_scaling {ε : ℝ} (hε : 0 < ε) (x : R3) :
    green (ε • x) = green x / ε := by
  unfold green
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  ring

theorem integral_greenReg_square {ε : ℝ} (hε : 0 < ε) :
    (∫ x, ‖greenReg ε x - green x‖ ^ 2) = ε * ((2 - π / 2) / (4 * π)) := by
  simp only [Real.norm_eq_abs, sq_abs]
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x ↦ (greenReg ε x - green x) ^ 2) ε (hR := hε.le)
  rw [show Module.finrank ℝ R3 = 3 by simp [R3]] at he
  calc
    _ = ε ^ 3 • ∫ y, (greenReg ε (ε • y) - green (ε • y)) ^ 2 := by
      rw [he, smul_inv_smul₀ (by positivity)]
    _ = ε * ∫ y, (greenReg 1 y - green y) ^ 2 := by
      rw [← integral_smul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [smul_eq_mul, greenReg_scaling hε, green_scaling hε, ← sub_div, div_pow]
      field_simp
    _ = _ := by rw [integral_greenReg_one_square]

theorem integrable_greenReg_square {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x ↦ ‖greenReg ε x - green x‖ ^ 2) volume := by
  apply Integrable.of_integral_ne_zero
  rw [integral_greenReg_square hε]
  have hp : 0 < 2 - π / 2 := by linarith [pi_lt_four]
  positivity

theorem greenReg_L2_error :
    Tendsto (fun ε : ℝ ↦ ∫ x, ‖greenReg ε x - green x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := he.mul_const ((2 - π / 2) / (4 * π))
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_greenReg_square hε).symm

end SeedCore.V5.B8Delta
