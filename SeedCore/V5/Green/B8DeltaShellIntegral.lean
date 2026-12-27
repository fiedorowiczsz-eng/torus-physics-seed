import SeedCore.V5.Green.B8DeltaSampleCompare
import SeedCore.V5.Green.B8DeltaCompactCore

/-!
Finite sums of translates commute with superposition against a compact
volume density. No regularity of the wrapping map is used in this exchange.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SeedCore.V5.B8Delta

variable {L R C : ℝ} {m n : ℕ} {f : R3 → ℝ}

theorem integrable_shell_average (hR : 0 < R) (hf : Continuous f) (hc : HasCompactSupport f)
    (z : R3) :
    Integrable (fun y ↦ shellSource R (z - y) * f y) volume := by
  have hd : Continuous (fun y ↦ shellSource R (z - y)) :=
    (shellSource_contDiff hR).continuous.comp (continuous_const.sub continuous_id)
  exact integrable_smul_test hd hf hc

theorem periodObservation_shellAverage (hR : 0 < R) (hf : Continuous f) (hc : HasCompactSupport f)
    (L : ℝ) (k : ℕ) (x : R3) :
    Integrable (fun y ↦ periodObservation L k (fun z ↦ shellSource R (z - y)) x * f y) volume ∧
    periodObservation L k (shellAverage R f) x =
      ∫ y, periodObservation L k (fun z ↦ shellSource R (z - y)) x * f y := by
  let h := periodMesh L k
  let w := fun i : Cube k ↦ h ^ 3 * (pointGreen k i / h)
  let p := fun i : Cube k ↦ wrap L (grid h i + x)
  let F := fun (i : Cube k) (y : R3) ↦ w i * (shellSource R (p i - y) * f y)
  have hi (i : Cube k) : Integrable (F i) volume :=
    (integrable_shell_average hR hf hc (p i)).const_mul _
  have he (y : R3) : periodObservation L k (fun z ↦ shellSource R (z - y)) x * f y =
      ∑ i, F i y := by
    simp only [periodObservation, torusSample, sampledPotential, Finset.sum_mul, Function.comp_apply,
      F, w, p, h, mul_assoc]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul (w i)
    (fun y ↦ shellSource R (p i - y) * f y)).symm

theorem meshGap_shellAverage (hR : 0 < R) (hf : Continuous f) (hc : HasCompactSupport f)
    (L : ℝ) (m n : ℕ) (x : R3) :
    meshGap L m n (shellAverage R f) x =
      ∫ y, meshGap L m n (fun z ↦ shellSource R (z - y)) x * f y := by
  obtain ⟨hi, he⟩ := periodObservation_shellAverage hR hf hc L m x
  obtain ⟨hj, he'⟩ := periodObservation_shellAverage hR hf hc L n x
  simp only [meshGap, sub_mul, he, he', integral_sub hi hj]

theorem meshGap_shellAverage_bound (hR : 0 < R) (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ y, R ≤ ‖y‖ → f y = 0) (x : R3)
    (hb : ∀ a : R3, ‖a‖ ≤ R → |meshGap L m n (fun z ↦ shellSource R (z + a)) x| ≤ C) :
    |meshGap L m n (shellAverage R f) x| ≤ C * ∫ y, ‖f y‖ := by
  rw [meshGap_shellAverage hR hf hc, ← Real.norm_eq_abs, ← integral_const_mul]
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hc
  apply norm_integral_le_of_norm_le (hi.norm.const_mul C)
  filter_upwards with y
  by_cases hy : R ≤ ‖y‖
  · rw [hs _ hy, mul_zero, norm_zero, mul_zero]
  · rw [norm_mul, Real.norm_eq_abs]
    have hu := hb (-y) (by rw [norm_neg]; linarith)
    simp only [← sub_eq_add_neg] at hu
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

end SeedCore.V5.B8Delta
