import SeedCore.V5.Green.B8DeltaAffine

/-!
Local affine interpolation is stable under uniformly second-order
perturbations of all samples. Four values suffice even in a corner cell.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h C M : ℝ} {f : R3 → ℝ} {u : Cube k → ℝ}

def sampleSlope (h : ℝ) (u : Cube k → ℝ) (a : Fin 3) (i : Cube k) :=
  (u (neighborIndex i a) - u i) / neighborStep h i a

def affineGrid (k : ℕ) (u : Cube k → ℝ) (x : R3) :=
  periodField 1 k u x + ∑ a, (x a - periodField 1 k (fun i ↦ grid (periodMesh 1 k) i a) x) *
    periodField 1 k (sampleSlope (periodMesh 1 k) u a) x

theorem affineGrid_measurable (k : ℕ) (u : Cube k → ℝ) : Measurable (affineGrid k u) := by
  refine (measurable_periodField 1 k u).add (Finset.measurable_fun_sum _ fun a _ ↦ ?_)
  exact ((show Measurable (fun x : R3 ↦ x a) by fun_prop).sub
    (measurable_periodField 1 k _)).mul (measurable_periodField 1 k _)

theorem sampleSlope_bound (hk : 1 ≤ k) (hh : 0 < h) (hf : ContDiff ℝ 4 f)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M)
    (hu : ∀ i, |u i - f (grid h i)| ≤ C * h ^ 2) (i : Cube k) (a : Fin 3) :
    |sampleSlope h u a i - fderiv ℝ f (grid h i) (axes a)| ≤ (2 * C + M / 2) * h := by
  have he := affine_step hf hM hk hh i a
  have ht := neighborStep_abs hh i a
  have hn : neighborStep h i a ≠ 0 := abs_pos.mp (ht.symm ▸ hh)
  have h₁ := hu (neighborIndex i a)
  have h₂ := hu i
  rw [sampleSlope, div_sub' hn, abs_div, ht, div_le_iff₀ hh]
  rw [abs_le] at he h₁ h₂ ⊢
  constructor <;> linarith

theorem affineGrid_rate (hk : 1 ≤ k) (hf : ContDiff ℝ 4 f)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M)
    (hu : ∀ i, |u i - f (grid (periodMesh 1 k) i)| ≤ C * periodMesh 1 k ^ 2)
    {x : R3} (hx : x ∈ periodCell 1) :
    |affineGrid k u x - f x| ≤ (13 * C + 5 * M) * periodMesh 1 k ^ 2 := by
  obtain ⟨i, hi, he⟩ := periodField_node one_pos k hx
  let h := periodMesh 1 k
  let y := grid h i
  let v := x - y
  let A := fderiv ℝ f y
  have hp : 0 < h := periodMesh_pos one_pos k
  have hm := (norm_nonneg _).trans (hM 0)
  have hv : ‖v‖ ≤ 2 * h := by unfold v; rw [norm_sub_rev]; exact hi
  have hd : (∑ a, v a * A (axes a)) = A v := by
    have hr : ∑ a, v a • axes a = v := axes.sum_repr v
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg A hr
  have hs : |(∑ a, v a * sampleSlope h u a i) - A v| ≤ 6 * (2 * C + M / 2) * h ^ 2 := by
    rw [← hd, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a : Fin 3, 2 * h * ((2 * C + M / 2) * h) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [← mul_sub, abs_mul]
        have hv' : |v a| ≤ 2 * h := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ _).trans hv
        exact mul_le_mul hv' (sampleSlope_bound hk hp hf hM hu i a) (abs_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]; ring
  have ht : |f x - f y - A v| ≤ 2 * M * h ^ 2 := by
    have hr := affine_taylor hf hM y v
    rw [show y + v = x from add_sub_cancel _ _] at hr
    refine hr.trans ?_
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hm
    linarith
  have h₁ : |u i - f y| ≤ C * h ^ 2 := hu i
  simp only [affineGrid, he]
  change |u i + (∑ a, v a * sampleSlope h u a i) - f x| ≤ (13 * C + 5 * M) * h ^ 2
  rw [abs_le] at h₁ hs ht ⊢
  constructor <;> linarith

end SeedCore.V5.B8Delta
