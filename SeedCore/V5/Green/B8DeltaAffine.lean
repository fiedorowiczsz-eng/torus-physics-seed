import SeedCore.V5.Green.B8DeltaTorusCells

/-!
One-sided coordinate slopes on a cube of sampled values. No periodic
identification is made at the boundary, because the regular part after
subtraction of the free-space pole need not be periodic.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h : ℝ} {M : ℝ} {f : R3 → ℝ}

def neighborIndex (i : Cube k) (a : Fin 3) : Cube k :=
  Function.update i a (if (i a).val = 0 then ⟨min 1 k, by omega⟩
    else ⟨(i a).val - 1, by omega⟩)

def neighborStep (h : ℝ) (i : Cube k) (a : Fin 3) :=
  if (i a).val = 0 then h else -h

theorem neighborStep_abs (hh : 0 < h) (i : Cube k) (a : Fin 3) :
    |neighborStep h i a| = h := by
  unfold neighborStep
  split <;> simp [abs_of_pos hh]

theorem grid_neighborIndex (hk : 1 ≤ k) (h : ℝ) (i : Cube k) (a : Fin 3) :
    grid h (neighborIndex i a) = grid h i + neighborStep h i a • axes a := by
  ext b
  by_cases hab : b = a
  · subst b
    by_cases hi : (i a).val = 0
    · simp [grid_apply, neighborIndex, neighborStep, hi, min_eq_left hk, axes]
      ring
    · simp [grid_apply, neighborIndex, neighborStep, hi, Nat.cast_sub (show 1 ≤ (i a).val by omega),
        axes]
      ring
  · simp [neighborIndex, hab, axes]

theorem affine_taylor (hf : ContDiff ℝ 4 f) (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M)
    (x v : R3) :
    |f (x + v) - f x - fderiv ℝ f x v| ≤ M * ‖v‖ ^ 2 / 2 := by
  let g := fun t : ℝ ↦ f (x + t • v)
  have hg : ContDiff ℝ 4 g := by unfold g; fun_prop
  have hg₂ : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  obtain ⟨s, _, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) (by norm_num : (0 : ℝ) ≠ 1) hg₂.contDiffOn
  rw [taylor_one_formula hg one_ne_zero] at he
  have hb : ‖iteratedDeriv 2 g s‖ ≤ M * ‖v‖ ^ 2 := by
    unfold g
    rw [derivative_along_line hf _ _ _ (by decide : 2 ≤ 4)]
    refine ((iteratedFDeriv ℝ 2 f (x + s • v)).le_opNorm _).trans ?_
    simpa using mul_le_mul_of_nonneg_right (hM (x + s • v)) (sq_nonneg ‖v‖)
  have hl : iteratedDeriv 1 g 0 = fderiv ℝ f x v := by
    unfold g
    rw [derivative_along_line hf x v 0 (by decide : 1 ≤ 4), iteratedFDeriv_one_apply]
    simp
  rw [hl, show g 1 = f (x + v) by simp [g], show g 0 = f x by simp [g]] at he
  norm_num [Nat.factorial] at he
  rw [Real.norm_eq_abs, abs_le] at hb
  rw [abs_le]
  constructor <;> linarith

theorem affine_step (hf : ContDiff ℝ 4 f) (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M)
    (hk : 1 ≤ k) (hh : 0 < h) (i : Cube k) (a : Fin 3) :
    |f (grid h (neighborIndex i a)) - f (grid h i) -
      neighborStep h i a * fderiv ℝ f (grid h i) (axes a)| ≤ M * h ^ 2 / 2 := by
  have he := affine_taylor hf hM (grid h i) (neighborStep h i a • axes a)
  rwa [← grid_neighborIndex hk, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    axes.orthonormal.norm_eq_one, mul_one, neighborStep_abs hh] at he

end SeedCore.V5.B8Delta
