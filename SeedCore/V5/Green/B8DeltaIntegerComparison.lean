import SeedCore.V5.Green.B8DeltaIntegerMaximum
import SeedCore.V5.Green.B8DeltaIntegerResidual

/-!
Compare two physical volumes at fixed lattice spacing. The correction
from the continuum periodic problem removes the constant background.
The boundary error is of order N⁻³ and the remaining source is of order
N⁻⁵. A quadratic barrier transfers the same N⁻³ bound to the pole.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k j : ℕ} {m : Z3} {B C : ℝ}

theorem finiteRemainder_boundary (hb : 0 ≤ B)
    (hu : ∀ i : ℕ, ∀ n : Z3, ‖integerPoint n‖ < width i / 2 →
      |finiteRemainder i n - green (integerPoint n)| ≤ B / (‖integerPoint n‖ + 1) ^ 3)
    (hk : 8 ≤ width k) (hj : k ≤ j) (hl : width k / 4 ≤ ‖integerPoint m‖)
    (hr : ‖integerPoint m‖ < width k / 4 + 1) :
    |(finiteRemainder k - finiteRemainder j) m| ≤ 128 * B / width k ^ 3 := by
  have hp := width_pos k
  have h₁ := hu k m (by linarith)
  have h₂ := hu j m (by linarith [width_mono hj])
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_div]
  calc
    _ ≤ (B + B) / (width k / 4) ^ 3 := by gcongr; linarith
    _ = _ := by ring

theorem finiteRemainder_interior (hc : 0 < C)
    (hu : ∀ i : ℕ, ∀ n : Z3, ‖integerPoint n‖ < width i / 2 →
      |integerLap (finiteRemainder i) n - integerSource n| ≤ C / width i ^ 5)
    (hj : k ≤ j) (hr : ‖integerPoint m‖ < width k / 4) :
    |integerLap (finiteRemainder k - finiteRemainder j) m| ≤ 2 * C / width k ^ 5 := by
  have hp := width_pos k
  have h₁ := hu k m (by linarith)
  have h₂ := hu j m (by linarith [width_mono hj])
  rw [abs_sub_comm] at h₂
  rw [integerLap_sub, two_mul, add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ (h₂.trans (by gcongr; exact width_mono hj)))

theorem finiteRemainder_comparison :
    ∃ D : ℝ, 0 < D ∧ ∀ k j : ℕ, 8 ≤ width k → k ≤ j →
      ∀ m : Z3, ‖integerPoint m‖ < width k / 4 + 1 →
        |finiteRemainder k m - finiteRemainder j m| ≤ D / width k ^ 3 := by
  obtain ⟨B, hb, hB⟩ := finiteRemainder_near
  obtain ⟨C, hc, hC⟩ := finiteRemainder_lap
  refine ⟨128 * B + 2 * C, by positivity, ?_⟩
  intro k j hk hj m hm
  have hp := width_pos k
  have he := integerBall_comparison (by positivity : 0 < width k / 4)
    (by positivity : 0 < 2 * C / width k ^ 5) (finiteRemainder k - finiteRemainder j)
    (fun _ hn ↦ finiteRemainder_interior hc hC hj hn)
    (fun _ hl hr ↦ finiteRemainder_boundary hb hB hk hj hl hr) m hm
  rw [add_div]
  refine he.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ 2 * C / width k ^ 5 * width k ^ 2 := by gcongr; linarith
    _ = _ := by field_simp

theorem width_tendsto : Tendsto width atTop atTop :=
  tendsto_atTop_mono (fun k : ℕ ↦ le_add_of_nonneg_right (a := (k : ℝ)) zero_le_one)
    tendsto_natCast_atTop_atTop

theorem width_inverse_cube (D : ℝ) :
    Tendsto (fun k : ℕ ↦ D / width k ^ 3) atTop (𝓝 0) :=
  ((tendsto_pow_atTop (n := 3) (by decide)).comp width_tendsto).const_div_atTop D

end SeedCore.V5.B8Delta
