import SeedCore.V5.Optics.B5ShapiroIntegral
import SeedCore.L5_OpticalStabilityAndRemainder

/-!
Siatka symetryczna dla pełnego wskaźnika. Dopuszczamy skończoną masę
w obszarze regularności metryki, bez rozwijania względem siły pola.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Set Filter Topology
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_SUNConfinementAndOpticalMetric

variable {γ GM b L : ℝ}

theorem radial_regular (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b) (x : ℝ) :
    let Φ := -GM / √(x ^ 2 + b ^ 2)
    0 < 1 + 2 * Φ ∧ 0 < 1 - 2 * γ * Φ ∧ 0 < opticalIndex γ Φ := by
  let r := √(x ^ 2 + b ^ 2)
  have hb' : 0 < b := by linarith
  have hr : b ≤ r := by
    simpa only [Real.sqrt_sq hb'.le] using Real.sqrt_le_sqrt
      (show b ^ 2 ≤ x ^ 2 + b ^ 2 by nlinarith)
  have hp := hb'.trans_le hr
  intro Φ
  have hs : Φ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  have hd : 0 < 1 + 2 * Φ := by
    change 0 < 1 + 2 * (-GM / r)
    field_simp
    linarith
  have hn : 0 < 1 - 2 * γ * Φ := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + γ by linarith) hs]
  exact ⟨hd, hn, Real.sqrt_pos.mpr (div_pos hn hd)⟩

theorem full_kernel_smooth (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b) :
    ContDiff ℝ 2 (shapiroFullIntegrand γ GM b) := by
  have hb' : 0 < b := by linarith
  have hp : ContDiff ℝ 2 (fun x : ℝ => -GM / √(x ^ 2 + b ^ 2)) := by
    apply ContDiff.div contDiff_const
    · exact ContDiff.sqrt (by fun_prop) (fun _ => by positivity)
    · intro x
      positivity
  unfold shapiroFullIntegrand opticalIndex
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.sqrt
  · exact (contDiff_const.sub (contDiff_const.mul hp)).div
      (contDiff_const.add (contDiff_const.mul hp)) (fun x => (radial_regular hγ hm hb x).1.ne')
  · intro x
    obtain ⟨hd, hn, _⟩ := radial_regular hγ hm hb x
    exact (div_pos hn hd).ne'

private theorem trapezoid_eq_endpoints (f : ℝ → ℝ) (N : ℕ) (he : f (-L) = f L) :
    2 * L / N * ((radialNodes L N).map f).sum = trapezoidal_integral f N (-L) L := by
  have hl (g : ℕ → ℝ) (n : ℕ) :
      ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
  rw [radialNodes, List.map_cons, List.sum_cons, List.map_map, hl,
    trapezoidal_integral, he, add_self_div_two, show 2 * L = L - -L by ring]
  rfl

theorem endpoint_sample_error {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hL : 0 < L) (he : f (-L) = f L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      |2 * L / N * ((radialNodes L N).map f).sum - (∫ x in (-L)..L, f x)| ≤ C / (N : ℝ) ^ 2 := by
  have hc : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := -L) (b := L)).exists_bound_of_continuousOn hc.continuousOn
  have hh (x : ℝ) : |iteratedDerivWithin 2 f (uIcc (-L) L) x| ≤ |B| := by
    by_cases hx : x ∈ uIcc (-L) L
    · rw [iteratedDerivWithin_eq_iteratedDeriv (n := 2)
        (uniqueDiffOn_uIcc (by linarith : -L ≠ L)) (by simpa using hf.contDiffAt) hx]
      simpa only [Real.norm_eq_abs] using (hB x hx).trans (le_abs_self B)
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure
        (by rwa [isClosed_uIcc.closure_eq]), abs_zero]
      exact abs_nonneg B
  refine ⟨|L - -L| ^ 3 * |B| / 12, by positivity, ?_⟩
  intro N hN
  rw [trapezoid_eq_endpoints f N he, div_div]
  exact trapezoidal_error_le_of_c2 hf.contDiffOn hh hN

theorem quadratic_limit {g : ℕ → ℝ} {a C : ℝ}
    (h : ∀ᶠ N in atTop, |g N - a| ≤ C / (N : ℝ) ^ 2) : Tendsto g atTop (𝓝 a) := by
  have hz : Tendsto (fun N : ℕ => C / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have hu := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow 2
    simpa only [one_div, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      div_eq_mul_inv, one_mul, inv_pow] using hu.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  simpa only [Real.norm_eq_abs] using h

theorem endpoint_sample_limit {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hL : 0 < L) (he : f (-L) = f L) :
    Tendsto (fun N : ℕ => 2 * L / N * ((radialNodes L N).map f).sum) atTop
      (𝓝 (∫ x in (-L)..L, f x)) := by
  obtain ⟨C, _, hc⟩ := endpoint_sample_error hf hL he
  exact quadratic_limit (C := C) ((eventually_gt_atTop 0).mono hc)

def fullSample (γ GM b L : ℝ) (N : ℕ) : ℝ :=
  2 * L / N * ((radialNodes L N).map (shapiroFullIntegrand γ GM b)).sum

theorem full_sample_error (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      |fullSample γ GM b L N - shapiroFullIntegral γ GM b L| ≤ C / (N : ℝ) ^ 2 := by
  apply endpoint_sample_error (full_kernel_smooth hγ hm hb) hL
  rw [shapiroFullIntegrand, shapiroFullIntegrand, neg_sq]

theorem full_sample_limit (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b) (hL : 0 < L) :
    Tendsto (fullSample γ GM b L) atTop (𝓝 (shapiroFullIntegral γ GM b L)) := by
  apply endpoint_sample_limit (full_kernel_smooth hγ hm hb) hL
  rw [shapiroFullIntegrand, shapiroFullIntegrand, neg_sq]

end SeedCore.V5.B5Shapiro
