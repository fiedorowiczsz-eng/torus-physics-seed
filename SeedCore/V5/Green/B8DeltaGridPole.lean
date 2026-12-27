import SeedCore.V5.Green.B8DeltaFreeStencil
import SeedCore.V5.Green.B8DeltaWeight

/-!
The actual sample at the pole is fixed by division in ℝ. Every other
point of the grid is at least one step away. These facts give a bound
valid also at the pole and all six neighboring sites.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

variable {h : ℝ} {k : ℕ} {x y : R3}

def integralGrid (h : ℝ) (x : R3) : Prop := ∀ a, ∃ z : ℤ, x a = h * (z : ℝ)

theorem integralGrid_grid (h : ℝ) (i : Cube k) : integralGrid h (grid h i) := by
  intro a
  exact ⟨((i a).val : ℤ) - ↑(k / 2), by push_cast; rfl⟩

theorem integralGrid_axis (h : ℝ) (a : Fin 3) : integralGrid h (h • axes a) := by
  intro b
  by_cases he : b = a
  · exact ⟨1, by simp [he, axes]⟩
  · exact ⟨0, by simp [he, axes]⟩

theorem integralGrid.add (hx : integralGrid h x) (hy : integralGrid h y) :
    integralGrid h (x + y) := by
  intro a
  obtain ⟨m, hm⟩ := hx a
  obtain ⟨n, hn⟩ := hy a
  exact ⟨m + n, by rw [PiLp.add_apply, hm, hn, Int.cast_add, mul_add]⟩

theorem integralGrid.sub (hx : integralGrid h x) (hy : integralGrid h y) :
    integralGrid h (x - y) := by
  intro a
  obtain ⟨m, hm⟩ := hx a
  obtain ⟨n, hn⟩ := hy a
  exact ⟨m - n, by rw [PiLp.sub_apply, hm, hn, Int.cast_sub, mul_sub]⟩

theorem integralGrid.norm_lower (hh : 0 < h) (hx : integralGrid h x) (hne : x ≠ 0) : h ≤ ‖x‖ := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! h
    exact hne (by ext a; exact h a)
  obtain ⟨m, hm⟩ := hx a
  have hn : m ≠ 0 := fun hz ↦ ha (by rw [hm, hz, Int.cast_zero, mul_zero])
  have hu : 1 ≤ |(m : ℝ)| := by exact_mod_cast (show 1 ≤ |m| from Int.add_one_le_of_lt (abs_pos.mpr hn))
  refine le_trans ?_ (PiLp.norm_apply_le x a)
  rw [Real.norm_eq_abs, hm, abs_mul, abs_of_pos hh]
  exact le_mul_of_one_le_right hh.le hu

theorem integralGrid.green_bound (hh : 0 < h) (hx : integralGrid h x) :
    |green x| ≤ 1 / (4 * π * h) := by
  rw [abs_of_nonneg (green_nonneg x)]
  by_cases hn : x = 0
  · simp only [hn, green, norm_zero, mul_zero, div_zero]
    positivity
  · rw [green]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (hx.norm_lower hh hn) (by positivity))

theorem integralGrid.stencil_bound (hh : 0 < h) (hx : integralGrid h x) :
    |freeStencil h green x| ≤ 12 * (1 / (4 * π * h)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, 4 * (1 / (4 * π * h)) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have h₀ := abs_le.mp (hx.green_bound hh)
      have h₁ := abs_le.mp ((hx.add (integralGrid_axis h a)).green_bound hh)
      have h₂ := abs_le.mp ((hx.sub (integralGrid_axis h a)).green_bound hh)
      rw [abs_le]
      constructor <;> linarith
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem freeStencil_green_grid :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → ∀ k : ℕ, ∀ i : Cube k,
      |freeStencil h green (grid h i)| ≤ B * h ^ 4 / siteRadius h i ^ 5 := by
  obtain ⟨C, hc, hu⟩ := freeStencil_green_far
  let A := 12 * 3 ^ 5 / (4 * π)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨max C A, hc.trans (le_max_left _ _), ?_⟩
  intro h hh k i
  have hp := siteRadius_pos hh i
  by_cases hs : 2 * h ≤ ‖grid h i‖
  · exact (hu h hh _ hs).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C A) (by positivity)) (by positivity))
  · calc
      _ ≤ 12 * (1 / (4 * π * h)) := (integralGrid_grid h i).stencil_bound hh
      _ = A * h ^ 4 / (3 * h) ^ 5 := by unfold A; field_simp
      _ ≤ _ := by
        have ht : siteRadius h i ≤ 3 * h := by unfold siteRadius; linarith
        gcongr
        exact le_max_right _ _

end SeedCore.V5.B8Delta
