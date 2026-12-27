import SeedCore.V5.Green.B8DeltaTruncation
import SeedCore.V5.Green.B8DeltaContinuumLimit
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
Convergence of the actual SEED point kernel on every compactly supported
continuous test, with no derivative on the test and no condition on its mean.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Laplacian
open scoped Topology ContDiff

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {f : R3 → ℝ}

theorem sampledPotential_smooth_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    Tendsto (fun j ↦ sampledPotential (k j) (h j) f) l (𝓝 (∫ x, green x * f x)) := by
  obtain ⟨C, hC, hφ⟩ := exists_truncated_solution hf hc
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have he : ∀ᶠ R : ℝ in atTop, 486 * C / R < ε / 2 :=
    ((tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop (486 * C)).eventually
      (gt_mem_nhds (half_pos hε))
  obtain ⟨R, hR, hsmall, φ, hφ₄, hφc, hφ₀, hs, hb⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (he.and hφ)).exists
  have hr : 0 < R := by linarith
  have ht := sampledPotential_coulomb_limit hh hL hφ₄ hφc
  have hφ₂ : ContDiff ℝ 2 φ := hφ₄.of_le (by norm_num)
  rw [show (∫ x, green x * (-(Δ φ x))) = φ 0 from
    integral_green_neg_laplacian hφ₂ hφc, hφ₀] at ht
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    (hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos),
    Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)] with j hj hj1 hj'
  have hu := sampledPotential_local_bound (k j) hj hj1 (by positivity : 0 ≤ 3 * R)
    (ψ := fun x ↦ f x - (-(Δ φ x))) hs (by positivity : 0 ≤ C / R ^ 3) hb
  rw [sampledPotential_sub, ← Real.dist_eq] at hu
  have hbound : 6 * (2 * (3 * R) + 3) ^ 2 * (C / R ^ 3) ≤ 486 * C / R := by
    calc
      _ ≤ 6 * (9 * R) ^ 2 * (C / R ^ 3) := by
        have hle : 2 * (3 * R) + 3 ≤ 9 * R := by linarith
        gcongr
      _ = _ := by field_simp; ring
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add
    (hu.trans_lt (hbound.trans_lt hsmall)) hj').trans_eq (add_halves ε))

/-- Uniform approximation, with control of the support independent of the tolerance. -/
theorem smooth_compact_approximation (hf : Continuous f) (hc : HasCompactSupport f)
    {R : ℝ} (hs : ∀ x, R ≤ ‖x‖ → f x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : R3 → ℝ, ContDiff ℝ 4 g ∧ HasCompactSupport g ∧
      (∀ x, R + 1 ≤ ‖x‖ → f x - g x = 0) ∧ (∀ x, |f x - g x| ≤ δ) := by
  obtain ⟨η, hη, hm⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) δ hδ
  obtain ⟨g, hg, ha⟩ := hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min hη one_pos)
  have hz (x : R3) (hx : R + 1 ≤ ‖x‖) : g x = 0 := by
    have hfx := hs x (by linarith)
    have h : dist (g x) (f x) ≤ 0 := by
      refine ha x 0 fun y hy ↦ ?_
      have hd : dist y x < 1 := (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)
      rw [dist_comm, dist_eq_norm] at hd
      rw [hs y (by linarith [norm_sub_norm_le x y]), hfx, dist_self]
    exact (dist_le_zero.mp h).trans hfx
  refine ⟨g, hg.of_le (by simp), ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (R + 1))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h ↦ hx (hz x h.le)
  · rw [hz x hx, hs x (by linarith), sub_zero]
  · rw [← Real.dist_eq, dist_comm]
    exact ha x δ fun _ hy ↦ (hm ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))).le

theorem integral_green_bound {g : R3 → ℝ} {S δ : ℝ} (hS : 0 < S)
    (hs : ∀ x, S ≤ ‖x‖ → g x = 0) (hδ : 0 ≤ δ) (hb : ∀ x, |g x| ≤ δ) :
    |∫ x, green x * g x| ≤ (∫ x, green x * cutoff S x) * δ := by
  have hi : Integrable (fun x ↦ green x * cutoff S x) volume :=
    integrable_green_smul (cutoff_smooth S).continuous (cutoff_compact hS)
  rw [← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const δ) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (green_nonneg x)]
  by_cases hx : S ≤ ‖x‖
  · rw [hs x hx, abs_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (green_nonneg x) unitCut.nonneg) hδ
  · rw [cutoff_one hS (le_of_not_ge hx), mul_one]
    exact mul_le_mul_of_nonneg_left (hb _) (green_nonneg _)

/-- Vague convergence of the signed lattice Green measures to the Euclidean
Coulomb density with the canonical volume. -/
theorem sampledPotential_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun j ↦ sampledPotential (k j) (h j) f) l (𝓝 (∫ x, green x * f x)) := by
  obtain ⟨R, hr, hs⟩ := compact_test_bound hc
  let S := R + 1
  have hS : 0 < S := by unfold S; positivity
  let D := 6 * (2 * S + 3) ^ 2
  let J := ∫ x, green x * cutoff S x
  have hj : 0 ≤ J := integral_nonneg fun x ↦ mul_nonneg (green_nonneg x) unitCut.nonneg
  have hd : 0 < D := by unfold D; positivity
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := ε / 2 / (D + J)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g, hg, hgc, hs', hb⟩ := smooth_compact_approximation hf hc hs hδ
  have he : dist (∫ x, green x * g x) (∫ x, green x * f x) ≤ J * δ := by
    have hif : Integrable (fun x ↦ green x * f x) volume := integrable_green_smul hf hc
    have hig : Integrable (fun x ↦ green x * g x) volume :=
      integrable_green_smul hg.continuous hgc
    rw [dist_comm, Real.dist_eq, ← integral_sub hif hig]
    simp only [← mul_sub]
    exact integral_green_bound (g := fun x ↦ f x - g x) hS hs' hδ.le hb
  have ht := sampledPotential_smooth_limit hh hL hg hgc
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    (hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos),
    Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)] with j h₁ h₂ h₃
  have hu := sampledPotential_local_bound (k j) h₁ h₂ hS.le (ψ := fun x ↦ f x - g x)
    hs' hδ.le hb
  rw [sampledPotential_sub, ← Real.dist_eq] at hu
  have hδ' : (D + J) * δ = ε / 2 := by
    unfold δ
    field_simp
  have htri := dist_triangle (sampledPotential (k j) (h j) f) (sampledPotential (k j) (h j) g)
    (∫ x, green x * g x)
  refine (dist_triangle _ (∫ x, green x * g x) _).trans_lt ?_
  change dist _ _ ≤ D * δ at hu
  linarith

/-- Every C² test is admissible also with the classical Laplacian sampled directly. -/
theorem sampledPotential_poisson (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Tendsto (fun j ↦ sampledPotential (k j) (h j) (fun x ↦ -(Δ f x))) l (𝓝 (f 0)) := by
  have ht := sampledPotential_limit hh hL (f := fun x ↦ -(Δ f x))
    (laplacian_continuous hf).neg (laplacian_compact hc).neg
  rw [show (∫ x, green x * (-(Δ f x))) = f 0 from integral_green_neg_laplacian hf hc] at ht
  exact ht

/-- A concrete diagonal without any hypothesis on how fast the box expands. -/
theorem sampledPotential_diagonal (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun n : ℕ ↦ sampledPotential ((n + 1) ^ 2) (1 / ((n : ℝ) + 1)) f) atTop
      (𝓝 (∫ x, green x * f x)) :=
  sampledPotential_limit (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 hf hc

end SeedCore.V5.B8Delta
