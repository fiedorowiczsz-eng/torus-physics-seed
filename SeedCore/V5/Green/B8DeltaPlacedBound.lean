import SeedCore.V5.Green.B8DeltaWeight

/-!
A single integrable bound controls the squared difference of the
two error fields and the absolute change in squared norm. The radial
majorant has integral 4πN in mesh units.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

theorem squared_change_bound {A B N u v : ℝ} {x : R3} (hN : 0 < N) (hx : x ≠ 0)
    (hu : |u - v| * (‖x‖ + N) ^ 2 ≤ A) (hv : |v| * ‖x‖ ^ 2 ≤ B) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| + ‖u - v‖ ^ 2 ≤ 2 * A * (A + B) / N ^ 2 * meshWeight N x := by
  have hp := norm_pos_iff.mpr hx
  have ha := (show 0 ≤ |u - v| * (‖x‖ + N) ^ 2 by positivity).trans hu
  have he : |u - v| * ‖x‖ ^ 2 ≤ A :=
    le_trans (by gcongr; exact le_add_of_nonneg_right hN.le) hu
  have ht : |u + v| ≤ |u - v| + 2 * |v| := by
    simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show u - v + 2 * v = u + v by ring] using abs_add_le (u - v) (2 * v)
  have hw : (|u + v| + |u - v|) * ‖x‖ ^ 2 ≤ 2 * (A + B) := by
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖x‖)]
  have hs := mul_le_mul hu hw (by positivity) ha
  have hq : |‖u‖ ^ 2 - ‖v‖ ^ 2| + ‖u - v‖ ^ 2 =
      |u - v| * (|u + v| + |u - v|) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_sub_sq, abs_mul]
    ring
  rw [hq, meshWeight, div_mul_div_cancel₀ (by positivity : N ^ 2 ≠ 0), le_div_iff₀ (by positivity)]
  convert hs using 1 <;> ring

end SeedCore.V5.B8Delta
