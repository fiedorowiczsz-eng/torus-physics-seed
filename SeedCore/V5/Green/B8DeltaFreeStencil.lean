import SeedCore.V5.Green.B8DeltaLocalSplit
import SeedCore.V5.Green.B8DeltaStencil

/-!
Taylor's estimate on a fixed annulus, then dilation to the distance of
the observation point. The bare Coulomb potential is treated separately
from the smooth part in the periodic stencil.
-/

set_option autoImplicit false

noncomputable section

open Filter Real InnerProductSpace Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {h M R : ℝ} {x : R3} {f g : R3 → ℝ}

def freeStencil (h : ℝ) (f : R3 → ℝ) (x : R3) :=
  ∑ a, (2 * f x - f (x + h • axes a) - f (x - h • axes a))

theorem freeStencil_taylor (hh : 0 < h) (hf : ContDiff ℝ 4 f)
    (hM : ∀ z, ‖iteratedFDeriv ℝ 4 f z‖ ≤ M) (x : R3) :
    |freeStencil h f x + h ^ 2 * Δ f x| ≤ M * h ^ 4 / 4 := by
  rw [freeStencil, laplacian_eq_iteratedFDeriv_orthonormalBasis f axes,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, M * h ^ 4 / 12 := Finset.sum_le_sum fun a _ ↦
      centered_taylor_axis hf hM hh x (axes a) (axes.orthonormal.norm_eq_one a)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem freeStencil_sub (h : ℝ) (f g : R3 → ℝ) (x : R3) :
    freeStencil h (f - g) x = freeStencil h f x - freeStencil h g x := by
  rw [freeStencil, freeStencil, freeStencil, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring

theorem freeStencil_congr (hh : 0 < h) (he : ∀ y, ‖y - x‖ ≤ h → f y = g y) :
    freeStencil h f x = freeStencil h g x := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hu : ‖h • axes a‖ = h := by
    rw [norm_smul, axes.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs, abs_of_pos hh]
  rw [he x (by simpa using hh.le), he (x + h • axes a) (by rw [add_sub_cancel_left, hu]),
    he (x - h • axes a) (by rw [sub_right_comm, sub_self, zero_sub, norm_neg, hu])]

theorem green_dilation (hR : 0 < R) (x : R3) : green (R • x) = green x / R := by
  rw [green, norm_smul, Real.norm_eq_abs, abs_of_pos hR, green]
  ring

theorem freeStencil_green_scale (hR : 0 < R) (h : ℝ) (x : R3) :
    freeStencil h green x = freeStencil (h / R) green (R⁻¹ • x) / R := by
  have he (y : R3) : green (R⁻¹ • y) = R * green y := by
    rw [green_dilation (inv_pos.mpr hR), div_inv_eq_mul, mul_comm]
  rw [freeStencil, freeStencil, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show h / R = R⁻¹ * h by ring, ← smul_smul, ← smul_add, ← smul_sub, he, he, he]
  field_simp

def greenBand : R3 → ℝ := outerKernel (1 / 8) - outerKernel 2

theorem greenBand_eq (hx : 1 / 4 ≤ ‖x‖) (hx' : ‖x‖ ≤ 2) : greenBand x = green x := by
  rw [greenBand, Pi.sub_apply, outerKernel, outerKernel,
    cutoff_zero (by norm_num : (0 : ℝ) < 1 / 8) (by linarith),
    cutoff_one (by norm_num) hx', sub_zero, one_mul, sub_self, zero_mul, sub_zero]

theorem greenBand_contDiff : ContDiff ℝ 4 greenBand :=
  (outerKernel_contDiff (by norm_num)).sub (outerKernel_contDiff (by norm_num))

theorem greenBand_compact : HasCompactSupport greenBand := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 4)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine le_of_not_gt fun h ↦ hx ?_
  rw [greenBand, Pi.sub_apply, outerKernel, outerKernel, cutoff_zero (by norm_num) (by linarith),
    cutoff_zero (by norm_num : (0 : ℝ) < 2) (by linarith), sub_self]

theorem greenBand_harmonic (hx : ‖x‖ = 1) : Δ greenBand x = 0 := by
  have he : greenBand =ᶠ[𝓝 x] green := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (show 1 / 4 < ‖x‖ by linarith)),
      continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖x‖ < 2 by linarith))]
      with y hy hy'
    exact greenBand_eq (le_of_lt hy) (le_of_lt hy')
  rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_green_of_ne_zero
    (norm_ne_zero_iff.mp (by linarith))]

theorem greenBand_stencil (hM : ∀ z, ‖iteratedFDeriv ℝ 4 greenBand z‖ ≤ M)
    (hh : 0 < h) (hh' : h ≤ 1 / 2) (hx : ‖x‖ = 1) :
    |freeStencil h green x| ≤ M * h ^ 4 / 4 := by
  have ht := freeStencil_taylor hh greenBand_contDiff hM x
  have he : freeStencil h greenBand x = freeStencil h green x := by
    refine freeStencil_congr hh fun y hy ↦ ?_
    have hb := abs_le.mp ((abs_norm_sub_norm_le y x).trans hy)
    exact greenBand_eq (by linarith) (by linarith)
  rwa [he, greenBand_harmonic hx, mul_zero, add_zero] at ht

theorem freeStencil_green_far :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, 0 < h → ∀ x : R3, 2 * h ≤ ‖x‖ →
      |freeStencil h green x| ≤ B * h ^ 4 / (‖x‖ + h) ^ 5 := by
  obtain ⟨M, hm, hM⟩ := fourth_derivative_bound greenBand_contDiff greenBand_compact
  refine ⟨8 * M, by positivity, ?_⟩
  intro h hh x hx
  have hp : 0 < ‖x‖ := by linarith
  have hn : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hs : h / ‖x‖ ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith)
  rw [freeStencil_green_scale hp, abs_div, abs_of_pos hp]
  calc
    _ ≤ M * (h / ‖x‖) ^ 4 / 4 / ‖x‖ :=
      div_le_div_of_nonneg_right (greenBand_stencil hM (by positivity) hs hn) hp.le
    _ = 8 * M * h ^ 4 / (2 * ‖x‖) ^ 5 := by ring
    _ ≤ _ := by gcongr; linarith

end SeedCore.V5.B8Delta
