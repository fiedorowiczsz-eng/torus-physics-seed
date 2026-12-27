import SeedCore.V5.Green.B8DeltaDecay
import SeedCore.V5.Green.B8DeltaProduct

/-!
Approximation by Laplacians of compact tests. Multiplying the free-space
Newton solution by a cutoff creates an error only in a distant annulus,
of uniform size O(R⁻³). At the origin the solution is unchanged.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory InnerProductSpace Laplacian Filter ContinuousLinearMap
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {f : R3 → ℝ} {M B R : ℝ} {x : R3}

theorem cutoff_product_error (hR : 0 < R) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ContDiff ℝ 2 f) (hΔ : Δ f x = 0)
    (hu : |f x| ≤ M / R)
    (hdu : ∀ v : R3, ‖v‖ = 1 → |along v f x| ≤ M / R ^ 2)
    (hχ : |Δ (cutoff R) x| ≤ B / R ^ 2)
    (hdχ : ∀ v : R3, ‖v‖ = 1 → |along v (cutoff R) x| ≤ B / R) :
    |Δ (cutoff R * f) x| ≤ 7 * B * M / R ^ 3 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_product ((cutoff_smooth R).of_le (by norm_num)) hf b,
    hΔ, mul_zero, zero_add]
  have h₁ : |f x * Δ (cutoff R) x| ≤ M / R * (B / R ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hu hχ (abs_nonneg _) (by positivity)
  have h₂ : |∑ i, 2 * along (b i) (cutoff R) x * along (b i) f x| ≤
      3 * (2 * (B / R) * (M / R ^ 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, 2 * (B / R) * (M / R ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hdχ _ (b.orthonormal.norm_eq_one i))
          (by norm_num)) (hdu _ (b.orthonormal.norm_eq_one i)) (abs_nonneg _) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Uniform compact approximation in the weighted norm relevant to Green mass.
The approximants retain the exact volume pairing. -/
theorem exists_truncated_solution (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ φ : R3 → ℝ, ContDiff ℝ 4 φ ∧ HasCompactSupport φ ∧
        φ 0 = (∫ y, green y * f y) ∧
        (∀ x, 3 * R ≤ ‖x‖ → f x - (-(Δ φ x)) = 0) ∧
        (∀ x, |f x - (-(Δ φ x))| ≤ C / R ^ 3) := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hp := poisson_newton hf₂ hc
  have hu : ContDiff ℝ 4 (newton f) :=
    hc.contDiff_convolution_right (n := 4) (lsmul ℝ ℝ) green_locallyIntegrable hf
  obtain ⟨A, M, hA, hM, hs, hd⟩ := newton_decay (hf.of_le (by norm_num)) hc
  obtain ⟨B, hB, hχ⟩ := cutoff_derivative_bounds
  refine ⟨7 * B * M, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * A)] with R hR
  have hr : 0 < R := by linarith
  let φ := cutoff R * newton f
  refine ⟨φ, (cutoff_smooth R).mul hu, (cutoff_compact hr).mul_right, ?_, ?_, ?_⟩
  · have h₀ : ‖(0 : R3)‖ ≤ R := by simpa using hr.le
    simp only [φ, Pi.mul_apply, cutoff_one hr h₀, one_mul, newton_eq, sub_zero, smul_eq_mul]
  · intro x hx
    have hz : φ =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      have h : 2 * R < ‖x‖ := by linarith
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp only [φ, Pi.mul_apply, cutoff_zero hr (le_of_lt hy), zero_mul]
    have hΔ : Δ φ x = 0 := by simpa using (laplacian_congr_nhds hz).eq_of_nhds
    rw [hs x (by linarith), hΔ, neg_zero, sub_zero]
  · intro x
    by_cases hx : ‖x‖ < R
    · have he : φ =ᶠ[𝓝 x] newton f := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
        simp only [φ, Pi.mul_apply, cutoff_one hr (le_of_lt hy), one_mul]
      have hΔ : -(Δ φ x) = f x := by
        rw [(laplacian_congr_nhds he).eq_of_nhds]
        exact congrFun hp.2 x
      rw [hΔ, sub_self, abs_zero]
      positivity
    · have hz := hs x (by linarith)
      have hΔ : Δ (newton f) x = 0 := by
        have h : -(Δ (newton f) x) = f x := congrFun hp.2 x
        linarith
      rw [hz, zero_sub, neg_neg]
      have hd' := hd R hR x (le_of_not_gt hx)
      have hχ' := hχ R hr x
      exact cutoff_product_error hr hM hB hp.1 hΔ hd'.1 hd'.2 hχ'.1 hχ'.2

end SeedCore.V5.B8Delta
