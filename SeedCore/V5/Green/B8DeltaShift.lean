import SeedCore.V5.Green.B8DeltaTranslation
import SeedCore.V5.Green.B8DeltaOperator

/-!
Physical translation of a sampled compact source. Displacements are
computed on the cyclic lattice. If a translation crosses a seam, both
the wrapped and unwrapped samples vanish.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h R B : ℝ} {f : R3 → ℝ}

theorem grid_coord_range (hh : 0 < h) (i : Cube k) (a : Fin 3) :
    -((↑(k / 2) : ℝ) * h) ≤ grid h i a ∧
      grid h i a ≤ ((k : ℝ) - ↑(k / 2)) * h := by
  have ha : ((i a).val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (i a).isLt
  rw [grid_apply]
  constructor
  · linarith [mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) (i a).val)]
  · linarith [mul_le_mul_of_nonneg_left ha hh.le]

theorem grid_shift_cases (h : ℝ) (p i : Cube k) (a : Fin 3) :
    let j := p - center k + i
    grid h j a = grid h i a + grid h p a ∨
    grid h j a = grid h i a + grid h p a + ((k : ℝ) + 1) * h ∨
    grid h j a + ((k : ℝ) + 1) * h = grid h i a + grid h p a := by
  intro j
  have he : j + center k = i + p := by unfold j; abel
  have hu := congrArg Fin.val (congrFun he a)
  have hj := (j a).isLt
  have hi := (i a).isLt
  have hp := (p a).isLt
  simp only [Pi.add_apply, Fin.val_add_eq_ite, center] at hu
  have hor : (j a).val + k / 2 = (i a).val + (p a).val ∨
      (j a).val + k / 2 = (i a).val + (p a).val + (k + 1) ∨
      (j a).val + k / 2 + (k + 1) = (i a).val + (p a).val := by
    split_ifs at hu <;> omega
  simp only [grid_apply]
  rcases hor with hv | hv | hv
  · left
    have h₁ : ((j a).val : ℝ) + ↑(k / 2) = (i a).val + ((p a).val : ℝ) := by exact_mod_cast hv
    linarith [congrArg (fun r : ℝ ↦ h * r) h₁]
  · right; left
    have h₁ : ((j a).val : ℝ) + ↑(k / 2) =
        (i a).val + ((p a).val : ℝ) + (k + (1 : ℝ)) := by exact_mod_cast hv
    linarith [congrArg (fun r : ℝ ↦ h * r) h₁]
  · right; right
    have h₁ : ((j a).val : ℝ) + ↑(k / 2) + (k + (1 : ℝ)) =
        (i a).val + ((p a).val : ℝ) := by exact_mod_cast hv
    linarith [congrArg (fun r : ℝ ↦ h * r) h₁]

theorem sample_grid_shift (hh : 0 < h) (hs : ∀ x, R ≤ ‖x‖ → f x = 0)
    (hk : R + B ≤ (↑(k / 2) : ℝ) * h) (p : Cube k) (hp : ‖grid h p‖ ≤ B) (i : Cube k) :
    f (grid h (p - center k + i)) = f (grid h i + grid h p) := by
  let j := p - center k + i
  by_cases he : ∀ a, grid h j a = grid h i a + grid h p a
  · exact congrArg f (by ext a; exact he a)
  push Not at he
  obtain ⟨a, ha⟩ := he
  have h₁ := grid_coord_range hh i a
  have h₂ := grid_coord_range hh j a
  have h₃ := (PiLp.norm_apply_le (grid h p) a).trans hp
  rw [Real.norm_eq_abs, abs_le] at h₃
  have h₄ := grid_end_le k hh
  change f (grid h j) = _
  rcases (grid_shift_cases h p i a).resolve_left ha with hw | hw
  · have hh' : grid h j a = grid h i a + grid h p a + ((k : ℝ) + 1) * h := hw
    rw [test_zero_coord hs (grid h j) a (.inl (by linarith)),
      test_zero_coord hs (grid h i + grid h p) a (.inr (by rw [PiLp.add_apply]; linarith))]
  · have hh' : grid h j a + ((k : ℝ) + 1) * h = grid h i a + grid h p a := hw
    rw [test_zero_coord hs (grid h j) a (.inr (by linarith)),
      test_zero_coord hs (grid h i + grid h p) a (.inl (by rw [PiLp.add_apply]; linarith))]

theorem meshNewton_shift (hh : 0 < h) (hs : ∀ x, R ≤ ‖x‖ → f x = 0)
    (hk : R + B ≤ (↑(k / 2) : ℝ) * h) (p : Cube k) (hp : ‖grid h p‖ ≤ B) :
    meshNewton k h f p = sampledPotential k h (fun y ↦ f (y + grid h p)) := by
  rw [meshNewton_eq, sampledPotential_eq k hh]
  let v := p - center k
  have heq : (∑ i : Cube k, chargeGreen (m := k) p i * f (grid h i)) =
      ∑ i : Cube k, pointGreen k i * f (grid h i + grid h p) := by
    refine (Equiv.sum_comp (Equiv.addLeft v)
      (fun i ↦ chargeGreen (m := k) p i * f (grid h i))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he := chargeGreen_translation (m := k) (center k) i (p - center k)
    rw [sub_add_cancel] at he
    exact congrArg₂ (· * ·) he (sample_grid_shift hh hs hk p hp i)
  exact congrArg (fun z : ℝ ↦ z * h ^ 2) heq

end SeedCore.V5.B8Delta
