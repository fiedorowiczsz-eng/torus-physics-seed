import SeedCore.V5.Green.B8DeltaTorusIdentity

/-!
The periodic operator inverts the positive Laplacian in both orders after
removal of the actual volume mean. Differentiation is justified locally
by an ordinary convolution against an integrable compact kernel.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ContinuousLinearMap Filter Laplacian
open scoped Convolution Topology

namespace SeedCore.V5.B8Delta

variable {L R : ℝ} {f : R3 → ℝ} {x : R3}

/-- Reversal of the zero extension for Mathlib's convention of convolution. -/
def torusLift (L : ℝ) (y : R3) := (periodCell L).indicator (torusGreen L) (-y)

theorem integrable_torusLift (hL : 0 < L) : Integrable (torusLift L) volume :=
  ((integrable_indicator_iff (measurableSet_periodCell L)).mpr (integrable_torusGreen hL)).comp_neg

theorem torusPotential_convolution (hL : 0 < L) (hf : Continuous f) :
    torusPotential L f = torusLift L ⋆[lsmul ℝ ℝ] f := by
  funext x
  rw [torusPotential_formula hL hf, convolution_lsmul,
    ← integral_neg_eq_self (fun y ↦ torusLift L y • f (x - y)) volume,
    ← integral_indicator (measurableSet_periodCell L)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ periodCell L
  · simp only [torusLift, neg_neg, Set.indicator_of_mem hy, sub_neg_eq_add, smul_eq_mul,
      add_comm x y]
  · simp only [torusLift, neg_neg, Set.indicator_of_notMem hy, zero_smul]

theorem torusPotential_cutoff (hL : 0 < L) (hf : Continuous f) (hr : L + ‖x‖ < R) :
    torusPotential L (cutoff R * f) =ᶠ[𝓝 x] torusPotential L f := by
  have hR : 0 < R := by linarith [norm_nonneg x]
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖x‖ < R - L by linarith))] with z hz
  change ‖z‖ < R - L at hz
  rw [torusPotential_formula hL ((cutoff_smooth _).continuous.mul hf), torusPotential_formula hL hf]
  refine setIntegral_congr_fun (measurableSet_periodCell L) fun y hy ↦ ?_
  have hy' := periodCell_subset_closedBall L hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy'
  have hu : ‖y + z‖ ≤ R := (norm_add_le _ _).trans (by linarith)
  rw [Pi.mul_apply, cutoff_one hR hu, one_mul]

theorem torusPotential_contDiff (hL : 0 < L) {n : ℕ} (hn : n ≤ 4) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (torusPotential L f) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  let R := L + ‖x‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hd : ContDiff ℝ n (cutoff R * f) := ((cutoff_smooth R).of_le (by exact_mod_cast hn)).mul hf
  have hu : ContDiff ℝ n (torusPotential L (cutoff R * f)) := by
    rw [torusPotential_convolution hL hd.continuous]
    exact (cutoff_compact hr).mul_right.contDiff_convolution_right (n := n) (lsmul ℝ ℝ)
      (integrable_torusLift hL).locallyIntegrable hd
  exact hu.contDiffAt.congr_of_eventuallyEq
    (torusPotential_cutoff hL hf.continuous (show L + ‖x‖ < R by unfold R; linarith)).symm

theorem along_torusPotential_compact (hL : 0 < L) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : R3) :
    along v (torusPotential L f) = torusPotential L (along v f) := by
  have hi := (integrable_torusLift hL).locallyIntegrable
  rw [torusPotential_convolution hL hf.continuous, torusPotential_convolution hL
    (along_continuous hf v)]
  funext x
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  rw [along, (hc.hasFDerivAt_convolution_right A hi hf x).fderiv,
    convolution_precompR_apply A hi (hc.fderiv ℝ) (hf.continuous_fderiv one_ne_zero)]
  rfl

theorem along_torusPotential (hL : 0 < L) (hf : ContDiff ℝ 1 f) (v : R3) :
    along v (torusPotential L f) = torusPotential L (along v f) := by
  funext x
  let R := L + ‖x‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hd : ContDiff ℝ 1 (cutoff R * f) := ((cutoff_smooth R).of_le (by norm_num)).mul hf
  have he := torusPotential_cutoff hL hf.continuous (show L + ‖x‖ < R by unfold R; linarith)
  calc
    _ = along v (torusPotential L (cutoff R * f)) x := by rw [along, along, he.fderiv_eq]
    _ = torusPotential L (along v (cutoff R * f)) x := by
      rw [along_torusPotential_compact hL hd (cutoff_compact hr).mul_right]
    _ = _ := by
      rw [torusPotential_formula hL (along_continuous hd v),
        torusPotential_formula hL (along_continuous hf v)]
      refine setIntegral_congr_fun (measurableSet_periodCell L) fun y hy ↦ ?_
      have hy' := periodCell_subset_closedBall L hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy'
      have hxy : ‖y + x‖ < R := (norm_add_le _ _).trans_lt (by unfold R; linarith)
      have hloc : cutoff R * f =ᶠ[𝓝 (y + x)] f := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hxy)] with z hz
        rw [Pi.mul_apply, cutoff_one hr (le_of_lt hz), one_mul]
      rw [along, along, hloc.fderiv_eq]

theorem torusPotential_laplacian_comm (hL : 0 < L) (hf : ContDiff ℝ 2 f) :
    Δ (torusPotential L f) = torusPotential L (Δ f) := by
  funext x
  have hd : ContDiff ℝ 2 (torusPotential L f) := torusPotential_contDiff hL (n := 2) (by decide) hf
  rw [laplacian_eq_sum_along axes hd.contDiffAt, torusPotential_formula hL (laplacian_continuous hf)]
  have he (v : R3) : along v (along v (torusPotential L f)) =
      torusPotential L (along v (along v f)) := by
    rw [along_torusPotential hL (hf.of_le (by norm_num)), along_torusPotential hL (along_contDiff hf v)]
  have hc (a : Fin 3) := along_continuous (along_contDiff hf (axes a)) (axes a)
  have ht (z : R3) : Δ f z = ∑ a, along (axes a) (along (axes a) f) z :=
    laplacian_eq_sum_along axes hf.contDiffAt
  simp_rw [he, fun a ↦ torusPotential_formula hL (hc a) x, ht, Finset.mul_sum]
  exact (integral_finsetSum _ (fun a _ ↦ integrable_torusGreen_mul hL
    (f := fun y ↦ along (axes a) (along (axes a) f) (y + x)) ((hc a).comp
      (continuous_id.add continuous_const)))).symm

theorem torusPotential_poisson (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f) :
    -(Δ (torusPotential L f)) = periodNormalized L f := by
  rw [torusPotential_laplacian_comm hL hf, ← torusPotential_neg_laplacian hL hp hf]
  funext x
  rw [Pi.neg_apply, torusPotential_formula hL (laplacian_continuous hf),
    torusPotential_formula hL (laplacian_continuous hf).neg]
  simp only [Pi.neg_apply, mul_neg, integral_neg]

theorem torusPotential_normalized (hL : 0 < L) (f : R3 → ℝ) :
    torusPotential L (periodNormalized L f) = torusPotential L f := by
  funext x
  have he (k : ℕ) : torusSample L k (periodNormalized L f) x = torusSample L k f x := by
    rw [periodNormalized, torusSample_sub, torusSample_const hL, sub_zero]
  simp only [torusPotential, he]

theorem torusPotential_zero_mean (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f) :
    periodMean L (torusPotential L f) = 0 := by
  have hd : ContDiff ℝ 2 (torusPotential L f) := torusPotential_contDiff hL (n := 2) (by decide) hf
  have he := torusPotential_neg_laplacian hL (torusPotential_periodic hL hp hf.continuous) hd
  rw [torusPotential_poisson hL hp hf, torusPotential_normalized hL f] at he
  have hu := congrFun he 0
  rw [periodNormalized, Pi.sub_apply] at hu
  linarith

/-- Existence and uniqueness for every C² periodic density, with its zero
mode removed on both sides. -/
theorem torus_poisson_unique (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f) :
    ∃! ψ : R3 → ℝ, cubePeriodic L ψ ∧ ContDiff ℝ 2 ψ ∧ periodMean L ψ = 0 ∧
      -(Δ ψ) = periodNormalized L f := by
  refine ⟨torusPotential L f,
    ⟨torusPotential_periodic hL hp hf.continuous, torusPotential_contDiff hL (n := 2) (by decide) hf,
      torusPotential_zero_mean hL hp hf, torusPotential_poisson hL hp hf⟩, ?_⟩
  rintro ψ ⟨hp', hψ, hm, he⟩
  have hu := torusPotential_neg_laplacian hL hp' hψ
  rw [he, torusPotential_normalized hL f] at hu
  simpa only [periodNormalized, hm, ← Pi.zero_def, sub_zero] using hu.symm

end SeedCore.V5.B8Delta
