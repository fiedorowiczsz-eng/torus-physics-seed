import SeedCore.V5.Green.B8DeltaCells
import SeedCore.V5.Green.B8DeltaTaylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Data.Fin.Rev

/-!
Symmetric quadrature on a cube of arbitrary period. Averaging over a
single reference cell recovers the exact volume integral from both shifts.
The reflection offset is needed for even periods.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h R : ℝ} {f : R3 → ℝ}

theorem cell_shift (h : ℝ) (i : Cube k) (u : R3) :
    grid h i + u ∈ cell h i ↔ u ∈ cell h (center k) := by
  simp [mem_cell]

theorem integral_cell_shift (h : ℝ) (i : Cube k) (f : R3 → ℝ) :
    (∫ u in cell h (center k), f (grid h i + u)) = ∫ y, (cell h i).indicator f y := by
  rw [← integral_indicator (measurableSet_cell h (center k)),
    ← integral_add_left_eq_self ((cell h i).indicator f) (grid h i)]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ cell h (center k)
  · rw [indicator_of_mem hu, indicator_of_mem ((cell_shift h i u).mpr hu)]
  · rw [indicator_of_notMem hu, indicator_of_notMem (mt (cell_shift h i u).mp hu)]

theorem sum_cell_source (hh : 0 < h) (hk : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → f x = 0) (x : R3) :
    (∑ i : Cube k, (cell h i).indicator f x) = f x := by
  by_cases hx : f x = 0
  · simp [indicator, hx]
  have hu : ‖x‖ ≤ (↑(k / 2) : ℝ) * h := (not_le.mp (mt (hs x) hx)).le.trans hk
  obtain ⟨i, hi⟩ := cell_exists hh hu
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hi _
  · intro j _ hj
    exact indicator_of_notMem (fun hj' ↦ hj (cell_unique hh hj' hi)) _
  · simp

theorem integral_shifted_samples (hh : 0 < h) (hk : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → f x = 0) (hf : Integrable f volume) :
    (∫ u in cell h (center k), ∑ i : Cube k, f (grid h i + u)) = ∫ x, f x := by
  rw [integral_finsetSum _ (fun i _ ↦ (hf.comp_add_left (grid h i)).restrict)]
  simp_rw [integral_cell_shift]
  rw [← integral_finsetSum _ (fun i _ ↦ hf.indicator (measurableSet_cell h i))]
  simp_rw [sum_cell_source hh hk hs]

def reverseIndex (k : ℕ) : Equiv.Perm (Cube k) where
  toFun i a := Fin.rev (i a)
  invFun i a := Fin.rev (i a)
  left_inv i := by funext a; exact Fin.rev_rev _
  right_inv i := by funext a; exact Fin.rev_rev _

def offset (k : ℕ) (h : ℝ) : R3 := WithLp.toLp 2 fun _ ↦ h * ((k : ℝ) - 2 * ↑(k / 2))

theorem reverseIndex_grid (h : ℝ) (i : Cube k) :
    grid h (reverseIndex k i) = offset k h - grid h i := by
  ext a
  change h * (((Fin.rev (i a)).val : ℝ) - ↑(k / 2)) =
    h * ((k : ℝ) - 2 * ↑(k / 2)) - grid h i a
  have he : (Fin.rev (i a)).val + (i a).val = k := by
    change k + 1 - ((i a).val + 1) + (i a).val = k
    omega
  have hh : ((Fin.rev (i a)).val : ℝ) + (i a).val = k := by exact_mod_cast he
  rw [grid_apply]
  linarith [congrArg (fun y : ℝ ↦ h * y) hh]

theorem offset_bound (k : ℕ) (hh : 0 < h) : ‖offset k h‖ ≤ 2 * h := by
  have h₀ : 2 * (↑(k / 2) : ℝ) ≤ k := by exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
  have h₁ : (k : ℝ) ≤ 2 * (↑(k / 2) : ℝ) + 1 :=
    by exact_mod_cast (show k ≤ 2 * (k / 2) + 1 by omega)
  have hu : ‖offset k h‖ ^ 2 ≤ 3 * h ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _a : Fin 3, h ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        change (h * ((k : ℝ) - 2 * ↑(k / 2))) ^ 2 ≤ h ^ 2
        exact pow_le_pow_left₀ (mul_nonneg hh.le (sub_nonneg.mpr h₀))
          (mul_le_of_le_one_right hh.le (by linarith)) 2
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith

theorem integral_shifted_samples_neg (hh : 0 < h) (hk : R + 2 * h ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → f x = 0) (hf : Integrable f volume) :
    (∫ u in cell h (center k), ∑ i : Cube k, f (grid h i - u)) = ∫ x, f x := by
  let g := fun x ↦ f (offset k h - x)
  have hg (x : R3) (hx : R + 2 * h ≤ ‖x‖) : g x = 0 := by
    apply hs
    have hu := norm_sub_norm_le x (offset k h)
    rw [norm_sub_rev] at hu
    linarith [offset_bound k hh]
  have he (u : R3) : (∑ i : Cube k, f (grid h i - u)) = ∑ i : Cube k, g (grid h i + u) := by
    rw [← Equiv.sum_comp (reverseIndex k) (fun i ↦ f (grid h i - u))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [reverseIndex_grid]
    unfold g
    congr 1
    abel
  simp_rw [he]
  rw [integral_shifted_samples hh hk hg (hf.comp_sub_left _)]
  exact integral_sub_left_eq_self f volume (offset k h)

end SeedCore.V5.B8Delta
