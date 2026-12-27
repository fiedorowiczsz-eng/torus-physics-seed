import SeedCore.V5.Green.B8DeltaPeriodicInverse
import SeedCore.V5.Green.B8DeltaGlobalLimit

/-!
Taylor consistency at the exact order of the weak problem. The modulus of
continuity of the Hessian replaces a bound on higher derivatives.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter InnerProductSpace Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {φ : R3 → ℝ} {M h L : ℝ}

theorem taylor_one_C2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : t ≠ 0) :
    taylorWithinEval f 1 (uIcc 0 t) 0 t = f 0 + t * iteratedDeriv 1 f 0 := by
  have he : iteratedDerivWithin 1 f (uIcc 0 t) 0 = iteratedDeriv 1 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.symm)
      (hf.of_le (by norm_num)).contDiffAt left_mem_uIcc
  rw [taylorWithinEval_succ, taylor_within_zero_eval, he]
  norm_num [Nat.factorial, smul_eq_mul]

theorem centered_taylor_C2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hh : 0 < h)
    (hM : ∀ t, |t| < h → |iteratedDeriv 2 f t - iteratedDeriv 2 f 0| ≤ M) :
    |2 * f 0 - f h - f (-h) + h ^ 2 * iteratedDeriv 2 f 0| ≤ M * h ^ 2 := by
  obtain ⟨s, hs, h₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) hh.ne hf.contDiffOn
  obtain ⟨t, ht, h₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) (neg_ne_zero.mpr hh.ne').symm hf.contDiffOn
  rw [taylor_one_C2 hf hh.ne'] at h₁
  rw [taylor_one_C2 hf (neg_ne_zero.mpr hh.ne')] at h₂
  norm_num [Nat.factorial] at h₁ h₂
  rw [uIoo_of_lt hh] at hs
  rw [uIoo_of_gt (neg_neg_of_pos hh)] at ht
  have hs' := abs_le.mp (hM s (by rw [abs_of_pos hs.1]; exact hs.2))
  have ht' := abs_le.mp (hM t (by rw [abs_of_neg ht.2]; linarith [ht.1]))
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hs'.2 (sq_nonneg h),
      mul_le_mul_of_nonneg_right ht'.2 (sq_nonneg h)]
  · linarith [mul_le_mul_of_nonneg_right hs'.1 (sq_nonneg h),
      mul_le_mul_of_nonneg_right ht'.1 (sq_nonneg h)]

theorem second_along_line (hφ : ContDiff ℝ 2 φ) (x v : R3) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ φ (x + s • v)) t =
      iteratedFDeriv ℝ 2 φ (x + t • v) (fun _ ↦ v) := by
  let L : ℝ →L[ℝ] R3 := ContinuousLinearMap.toSpanSingleton ℝ v
  have hf : ContDiff ℝ 2 (fun y ↦ φ (x + y)) := by fun_prop
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ 2 ((fun y ↦ φ (x + y)) ∘ L) t (fun _ ↦ 1) = _
  rw [L.iteratedFDeriv_comp_right hf t (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [L]

theorem centered_taylor_C2_uniform (hφ : ContDiff ℝ 2 φ) (L : ℝ) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ → ∀ x : R3, ‖x‖ ≤ L → ∀ v : R3, ‖v‖ = 1 →
      |2 * φ x - φ (x + h • v) - φ (x - h • v) +
        h ^ 2 * iteratedFDeriv ℝ 2 φ x ![v, v]| ≤ M * h ^ 2 := by
  have hu := (isCompact_closedBall (0 : R3) (L + 1)).uniformContinuousOn_of_continuous
    (hφ.continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousOn
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuousOn_iff.mp hu M hM
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  intro h hh hd x hx v hv
  let f := fun t : ℝ ↦ φ (x + t • v)
  have hf : ContDiff ℝ 2 f := by unfold f; fun_prop
  have hb (t : ℝ) (ht : |t| < h) : |iteratedDeriv 2 f t - iteratedDeriv 2 f 0| ≤ M := by
    have htv : ‖t • v‖ = |t| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    have h₁ : x + t • v ∈ closedBall (0 : R3) (L + 1) := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (by linarith [(lt_min_iff.mp hd).2])
    have h₂ : x ∈ closedBall (0 : R3) (L + 1) := by
      rw [mem_closedBall, dist_zero_right]
      linarith
    have h₃ : dist (x + t • v) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, htv]
      exact ht.trans (lt_min_iff.mp hd).1
    have hm := he _ h₁ _ h₂ h₃
    rw [dist_eq_norm] at hm
    let A := iteratedFDeriv ℝ 2 φ (x + t • v) - iteratedFDeriv ℝ 2 φ x
    unfold f
    rw [second_along_line hφ, second_along_line hφ, zero_smul, add_zero, ← Real.norm_eq_abs]
    change ‖A (fun _ ↦ v)‖ ≤ M
    have hn : ‖A‖ ≤ M := hm.le
    exact (A.le_opNorm _).trans (by simpa only [hv, Finset.prod_const_one, mul_one] using hn)
  have h := centered_taylor_C2 hf hh hb
  have hvv : (fun _ : Fin 2 ↦ v) = ![v, v] := by funext i; fin_cases i <;> rfl
  unfold f at h
  rw [second_along_line hφ x v 0, hvv] at h
  simpa only [zero_smul, add_zero, neg_smul, sub_eq_add_neg] using h

theorem periodic_stencil_C2 (hL : 0 < L) (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 2 φ)
    (hM : 0 < M) :
    ∀ᶠ k in atTop, ∀ i : Cube k,
      |stencilError (periodMesh L k) φ i| ≤ 3 * M * periodMesh L k ^ 2 := by
  obtain ⟨δ, hδ, hu⟩ := centered_taylor_C2_uniform hφ L hM
  filter_upwards [(periodMesh_tendsto L).eventually (gt_mem_nhds hδ)] with k hk
  intro i
  have hh := periodMesh_pos hL k
  have hw := periodMesh_width L k
  have hx : ‖grid (periodMesh L k) i‖ ≤ L := by
    obtain ⟨a, ha⟩ := exists_large_coord (grid (periodMesh L k) i)
    exact ha.trans ((grid_coord_half_period hh i a).trans_eq hw)
  rw [stencilError, periodic_stencil hp hw, laplacian_eq_iteratedFDeriv_orthonormalBasis φ axes,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, M * periodMesh L k ^ 2 := Finset.sum_le_sum fun a _ ↦
      hu _ hh hk _ hx (axes a) (axes.orthonormal.norm_eq_one a)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem periodic_stencil_defect_tendsto (hL : 0 < L) (hp : cubePeriodic L φ)
    (hφ : ContDiff ℝ 2 φ) :
    Tendsto (fun k ↦ gridPair k (periodMesh L k) φ -
      sampledPotential k (periodMesh L k) (fun x ↦ -(Δ φ x))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let M := (ε / 2) / (9 * L ^ 2)
  have hM : 0 < M := by unfold M; positivity
  filter_upwards [periodic_stencil_C2 hL hp hφ hM] with k hk
  rw [Real.dist_eq, sub_zero, sampledPotential_defect k (periodMesh_pos hL k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hm : (∑ i, |pointGreen k i|) ≤ 3 * ((k : ℝ) + 1) ^ 2 :=
    chargeGreen_abs_sum (m := k) (center k)
  calc
    _ ≤ ∑ i : Cube k, |pointGreen k i| * (3 * M * periodMesh L k ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hk i) (abs_nonneg _)
    _ ≤ 3 * ((k : ℝ) + 1) ^ 2 * (3 * M * periodMesh L k ^ 2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 9 * M * (((k : ℝ) + 1) * periodMesh L k) ^ 2 := by ring
    _ = ε / 2 := by rw [periodMesh_width]; unfold M; field_simp
    _ < ε := half_lt_self hε

end SeedCore.V5.B8Delta
