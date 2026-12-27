import SeedCore.V5.Green.B8DeltaGradient

/-!
Coordinate paths between nearby nodes. In a box disjoint from the pole,
the scaled potentials have an explicit common modulus of continuity.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h ρ δ L : ℝ} {x : R3} {i j : Cube k}

def inWindow (x : R3) (δ h : ℝ) (i : Cube k) : Prop :=
  ∀ a, |grid h i a - x a| ≤ δ

theorem inWindow_of_norm (hi : ‖grid h i - x‖ ≤ δ) : inWindow x δ h i := by
  intro a
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (grid h i - x) a).trans hi

theorem inWindow_update (hi : inWindow x δ h i) (hj : inWindow x δ h j) (a : Fin 3) :
    inWindow x δ h (Function.update i a (j a)) := by
  intro b
  by_cases hab : b = a
  · subst b
    simpa only [grid_apply, Function.update_self] using hj a
  · simpa only [grid_apply, Function.update_of_ne hab] using hi b

theorem grid_coord_mono (hh : 0 < h) {a : Fin 3} (hij : (i a).val ≤ (j a).val) :
    grid h i a ≤ grid h j a := by
  rw [grid_apply, grid_apply]
  gcongr

theorem window_axis_inc (hh : 0 < h) (u : Cube k → ℝ)
    (hu : ∀ i, inWindow x δ h i → ∀ a,
      |u i - u (after (n := side k) a i)| ≤ L * h)
    (a : Fin 3) (hi : inWindow x δ h i) (hj : inWindow x δ h j)
    (hrest : ∀ b, b ≠ a → i b = j b) (hij : (i a).val ≤ (j a).val) :
    |u i - u j| ≤ L * (grid h j a - grid h i a) := by
  have hall (n : ℕ) (v : Cube k) (hn : (v a).val + n = (j a).val)
      (hv : inWindow x δ h v) (hv' : ∀ b, b ≠ a → v b = j b) :
      |u v - u j| ≤ L * (grid h j a - grid h v a) := by
    induction n generalizing v with
    | zero =>
      have he : v = j := by
        funext b
        by_cases hab : b = a
        · subst b
          exact Fin.ext hn
        · exact hv' b hab
      simp [he]
    | succ n ih =>
      let w := after (n := side k) a v
      have hlast : v a ≠ Fin.last k := by
        intro he
        rw [he, Fin.val_last] at hn
        omega
      have hw : (w a).val = (v a).val + 1 := by
        simp [w, after, Fin.val_add_one, hlast]
      have hwb : ∀ b, b ≠ a → w b = j b := by
        intro b hb
        simp only [w, after, Function.update_of_ne hb, hv' b hb]
      have ha : grid h w a = grid h v a + h := by
        rw [grid_apply, grid_apply, hw, Nat.cast_add, Nat.cast_one]
        ring
      have hw' : inWindow x δ h w := by
        intro b
        by_cases hab : b = a
        · subst b
          have hl := grid_coord_mono (i := w) (j := j) (a := a) hh (by omega)
          rw [abs_le]
          exact ⟨by linarith [(abs_le.mp (hv a)).1], by linarith [(abs_le.mp (hj a)).2]⟩
        · simp only [grid_apply, hwb b hab]
          exact hj b
      have he := (abs_sub_le (u v) (u w) (u j)).trans
        (add_le_add (hu v hv a) (ih w (by omega) hw' hwb))
      refine he.trans_eq ?_
      rw [ha]
      ring
  exact hall ((j a).val - (i a).val) i (by omega) hi hrest

theorem window_axis (hh : 0 < h) (hL : 0 ≤ L) (u : Cube k → ℝ)
    (hu : ∀ i, inWindow x δ h i → ∀ a,
      |u i - u (after (n := side k) a i)| ≤ L * h)
    (a : Fin 3) (hi : inWindow x δ h i) (hj : inWindow x δ h j)
    (hrest : ∀ b, b ≠ a → i b = j b) : |u i - u j| ≤ L * (2 * δ) := by
  have h₁ := abs_le.mp (hi a)
  have h₂ := abs_le.mp (hj a)
  rcases le_total (i a).val (j a).val with he | he
  · exact (window_axis_inc hh u hu a hi hj hrest he).trans
      (mul_le_mul_of_nonneg_left (by linarith) hL)
  · rw [abs_sub_comm]
    exact (window_axis_inc hh u hu a hj hi (fun b hb ↦ (hrest b hb).symm) he).trans
      (mul_le_mul_of_nonneg_left (by linarith) hL)

theorem window_oscillation (hh : 0 < h) (hL : 0 ≤ L) (u : Cube k → ℝ)
    (hu : ∀ i, inWindow x δ h i → ∀ a,
      |u i - u (after (n := side k) a i)| ≤ L * h)
    (hi : inWindow x δ h i) (hj : inWindow x δ h j) :
    |u i - u j| ≤ 6 * L * δ := by
  let v := Function.update i 0 (j 0)
  let w := Function.update v 1 (j 1)
  have hv := inWindow_update hi hj 0
  have hw := inWindow_update hv hj 1
  have h₀ : |u i - u v| ≤ L * (2 * δ) := window_axis hh hL u hu 0 hi hv (by
    intro b hb; simp only [v, Function.update_of_ne hb])
  have h₁ : |u v - u w| ≤ L * (2 * δ) := window_axis hh hL u hu 1 hv hw (by
    intro b hb; simp only [w, Function.update_of_ne hb])
  have h₂ : |u w - u j| ≤ L * (2 * δ) := window_axis hh hL u hu 2 hw hj (by
    intro b hb
    fin_cases b
    · simp [w, v]
    · simp [w]
    · exact (hb rfl).elim)
  linarith [abs_sub_le (u i) (u v) (u j), abs_sub_le (u v) (u w) (u j)]

/-- Mesh-independent oscillation on an arbitrary small box away from the pole. -/
theorem scaledGreen_oscillation {b : Fin 3}
    (hh : 0 < h) (hr : 32 * h ≤ ρ) (hk : ρ ≤ (↑(k / 2) : ℝ) * h)
    (hx : 3 * ρ ≤ |x b|) (hδ : δ ≤ ρ)
    (hi : ‖grid h i - x‖ ≤ δ) (hj : ‖grid h j - x‖ ≤ δ) :
    |scaledGreen h i - scaledGreen h j| ≤ 6 * (fieldConstant / ρ ^ 2) * δ := by
  apply window_oscillation hh (div_nonneg fieldConstant_pos.le (sq_nonneg _))
    (scaledGreen h) _ (inWindow_of_norm hi) (inWindow_of_norm hj)
  intro w hw a
  apply scaledGreen_edge (b := b) hh hr hk _ a
  have he := abs_sub_le (x b) (grid h w b) 0
  rw [sub_zero, sub_zero, abs_sub_comm (x b)] at he
  linarith [hw b]

end SeedCore.V5.B8Delta
