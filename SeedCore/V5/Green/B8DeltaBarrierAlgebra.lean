import SeedCore.V5.Green.B8DeltaBase

/-!
Scalar inequalities for an interior estimate on the cubic lattice. We use
an explicit third-order polynomial bound for the reciprocal square root.
The fourth-order remainder follows from a polynomial factorization.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

def inverseRootPoly (u : ℝ) : ℝ :=
  1 - u / 2 + 3 * u ^ 2 / 8 - 5 * u ^ 3 / 16 + 4 * u ^ 4

theorem inverseRootPoly_bound {u : ℝ} (hu : -(1 / 2) ≤ u) :
    1 / √(1 + u) ≤ inverseRootPoly u := by
  let t := √(1 + u)
  have ht : 1 / 2 ≤ t := le_sqrt_of_sq_le (by linarith)
  have ht' : 0 < t := by linarith
  have he : u = t ^ 2 - 1 := by
    unfold t
    rw [sq_sqrt (by linarith)]
    ring
  change 1 / t ≤ inverseRootPoly u
  rw [div_le_iff₀ ht', he, ← sub_nonneg]
  have hid : inverseRootPoly (t ^ 2 - 1) * t - 1 = (t - 1) ^ 4 / 16 *
      (64 * t ^ 5 + 256 * t ^ 4 + 379 * t ^ 3 + 236 * t ^ 2 + (35 * t - 16)) := by
    unfold inverseRootPoly
    ring
  rw [hid]
  have hp : 0 ≤ 35 * t - 16 := by linarith
  positivity

theorem inverseRoot_step {s z : ℝ} (hs : 1024 ≤ s) (hz : z ^ 2 ≤ s) :
    1 / √(s + (1 + 2 * z)) ≤
      (1 / √s) * (1 - ((1 + 2 * z) / s) / 2 +
        3 * ((1 + 2 * z) / s) ^ 2 / 8 - 5 * ((1 + 2 * z) / s) ^ 3 / 16 +
        400 / s ^ 2) := by
  have hp : 0 < s := by linarith
  let u := (1 + 2 * z) / s
  have h₂ : u ^ 2 ≤ 10 / s := by
    unfold u
    rw [div_pow, div_le_div_iff₀ (by positivity) hp]
    have ha : (1 + 2 * z) ^ 2 ≤ 10 * s := by nlinarith [sq_nonneg (2 * z - 1)]
    nlinarith [mul_le_mul_of_nonneg_right ha hp.le]
  have hu : -(1 / 2) ≤ u := by
    have hu₂ : u ^ 2 ≤ 1 / 4 := h₂.trans ((div_le_iff₀ hp).mpr (by linarith))
    nlinarith
  have h₄ : 4 * u ^ 4 ≤ 400 / s ^ 2 := by
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg u) h₂ 2)
      (by norm_num : (0 : ℝ) ≤ 4)
    rw [← pow_mul, div_pow (10 : ℝ)] at he
    exact he.trans_eq (by ring)
  rw [show s + (1 + 2 * z) = s * (1 + u) by unfold u; field_simp,
    sqrt_mul hp.le, show 1 / (√s * √(1 + u)) = 1 / √s * (1 / √(1 + u)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (inverseRootPoly_bound hu).trans (add_le_add le_rfl h₄)

theorem inverseRoot_pair {s z : ℝ} (hs : 1024 ≤ s) (hz : z ^ 2 ≤ s) :
    (1 / √s) * (1 / s - (3 * z ^ 2 + 801) / s ^ 2) ≤
      2 * (1 / √s) - 1 / √(s + (1 + 2 * z)) - 1 / √(s + (1 + 2 * (-z))) := by
  have hp : 0 < s := by linarith
  have h₁ := inverseRoot_step hs hz
  have h₂ := inverseRoot_step (s := s) (z := -z) hs (by simpa using hz)
  have hpos : 0 ≤ (1 / √s) * (1 / (4 * s ^ 2) +
      (5 / 8 + 15 / 2 * z ^ 2) / s ^ 3) := by positivity
  linear_combination h₁ + h₂ + hpos

/-- Smoothly flattened reciprocal radius below R and zero above R. -/
def shellWeight (R s : ℝ) : ℝ :=
  if s ≤ R ^ 2 then 1 / √s - 3 / (2 * R) + s / (2 * R ^ 3) else 0

theorem shellWeight_factor {R s : ℝ} (hr : 0 < R) (hs : 0 < s) :
    1 / √s - 3 / (2 * R) + s / (2 * R ^ 3) =
      (R - √s) ^ 2 * (2 * R + √s) / (2 * R ^ 3 * √s) := by
  field_simp
  have hs' := sq_sqrt hs.le
  linear_combination -√s * hs'

theorem shellWeight_nonneg {R s : ℝ} (hr : 0 < R) (hs : 0 < s) : 0 ≤ shellWeight R s := by
  unfold shellWeight
  split
  · rw [shellWeight_factor hr hs]
    positivity
  · exact le_rfl

theorem shellWeight_le {R s : ℝ} (hr : 0 < R) (hs : 0 < s) :
    shellWeight R s ≤ 1 / √s - 3 / (2 * R) + s / (2 * R ^ 3) := by
  unfold shellWeight
  split
  · exact le_rfl
  · rw [shellWeight_factor hr hs]
    positivity

theorem shellWeight_boundary {R s : ℝ} (hr : 2 ≤ R) (hs : 0 < s) (hx : R - 1 ≤ √s) :
    shellWeight R s ≤ 3 / R ^ 3 := by
  have hp : 0 < R := by linarith
  unfold shellWeight
  split
  next h =>
    rw [shellWeight_factor hp hs]
    have h₁ : √s ≤ R := (sqrt_le_iff.mpr ⟨hp.le, h⟩)
    have h₂ : (R - √s) ^ 2 ≤ 1 := by nlinarith
    have h₃ : (R - √s) ^ 2 * (2 * R + √s) ≤ 6 * √s :=
      (mul_le_of_le_one_left (by positivity) h₂).trans (by linarith)
    exact (div_le_div_of_nonneg_right h₃ (by positivity)).trans_eq (by field_simp; norm_num)
  next => positivity

end SeedCore.V5.B8Delta
