import SeedCore.V5.Green.B8DeltaTorusCubic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
The unit-period regular part has Hessian I/3 at the pole. Cubic
reflections kill mixed terms and coordinate permutations equalize the
diagonal entries. The compensating background fixes the trace.
-/

set_option autoImplicit false

noncomputable section

open Filter InnerProductSpace Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {x : R3}

def robinHessian : R3 →L[ℝ] R3 →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (poleRemainder 1)) 0

theorem poleRemainder_isometry (T : R3 → R3) (hn : ∀ y, ‖T y‖ = ‖y‖)
    (ht : ∀ y ∈ periodInterior 1, y ≠ 0 → torusGreen 1 (T y) = torusGreen 1 y)
    (hx : ‖x‖ < 1 / 8) :
    poleRemainder 1 (T x) = poleRemainder 1 x := by
  by_cases he : x = 0
  · have hh : T x = 0 := norm_eq_zero.mp (by rw [hn, he, norm_zero])
    rw [hh, he]
  have hi : x ∈ periodInterior 1 := mem_period_window (A := 2) le_rfl (by linarith)
  have he' := ht x hi he
  rw [torusGreen_near_pole one_pos (by rwa [hn]) (norm_ne_zero_iff.mp
    ((hn x).trans_ne (norm_ne_zero_iff.mpr he))), torusGreen_near_pole one_pos hx he,
    green, green, hn] at he'
  exact add_left_cancel he'

theorem robinHessian_line (v : R3) :
    iteratedDeriv 2 (fun t : ℝ ↦ poleRemainder 1 (t • v)) 0 = robinHessian v v := by
  have he := second_along_line (poleRemainder_contDiff one_pos) 0 v 0
  simpa only [zero_add, zero_smul, iteratedFDeriv_two_apply, robinHessian] using he

theorem robinHessian_isometry (T : R3 → R3) (hn : ∀ y, ‖T y‖ = ‖y‖)
    (ht : ∀ y ∈ periodInterior 1, y ≠ 0 → torusGreen 1 (T y) = torusGreen 1 y)
    {v w : R3} (he : ∀ t : ℝ, T (t • v) = t • w) :
    robinHessian w w = robinHessian v v := by
  have hs : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
    simpa using (line_hasDerivAt 0 v).continuousAt.tendsto
  rw [← robinHessian_line, ← robinHessian_line]
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hs.eventually (Metric.ball_mem_nhds (0 : R3)
    (by norm_num : (0 : ℝ) < 1 / 8))] with t ht'
  rw [← he]
  exact poleRemainder_isometry T hn ht (mem_ball_zero_iff.mp ht')

theorem robinHessian_diagonal_eq (a b : Fin 3) :
    robinHessian (axes b) (axes b) = robinHessian (axes a) (axes a) := by
  let σ := Equiv.swap a b
  refine robinHessian_isometry (reindexPoint σ) (norm_reindexPoint σ)
    (fun _ hx hn ↦ torusGreen_reindex one_pos hx hn σ) ?_
  intro t
  ext c
  change (t • axes a) (σ c) = (t • axes b) c
  by_cases hc : c = b
  · simp [hc, σ, axes]
  · have hu : σ c ≠ a := by
      have hh : σ b = a := Equiv.swap_apply_right a b
      exact fun he ↦ hc (σ.injective (he.trans hh.symm))
    simp [axes, hc, hu]

theorem robinHessian_trace :
    ∑ a, robinHessian (axes a) (axes a) = 1 := by
  have hz : (0 : R3) ∈ periodCell 1 := periodCell_contains (by norm_num)
  have he := poleRemainder_laplacian one_pos 0
  rw [periodShell_eq one_pos hz, shellSource_inner (by norm_num) (by norm_num),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ axes] at he
  simpa [iteratedFDeriv_two_apply, robinHessian] using he

theorem robinHessian_diagonal (a : Fin 3) : robinHessian (axes a) (axes a) = 1 / 3 := by
  have he := robinHessian_trace
  rw [Fin.sum_univ_three, robinHessian_diagonal_eq a 0, robinHessian_diagonal_eq a 1,
    robinHessian_diagonal_eq a 2] at he
  linarith

theorem robinHessian_mixed {a b : Fin 3} (hab : a ≠ b) :
    robinHessian (axes a) (axes b) = 0 := by
  have he : robinHessian (axes b - axes a) (axes b - axes a) =
      robinHessian (axes b + axes a) (axes b + axes a) := by
    refine robinHessian_isometry (flipPoint a) (norm_flipPoint a)
      (fun _ hx hn ↦ torusGreen_flip one_pos hx hn a) ?_
    intro t
    ext c
    change (if c = a then -(t • (axes b + axes a)) c else
      (t • (axes b + axes a)) c) = (t • (axes b - axes a)) c
    by_cases hc : c = a
    · simp [hc, axes, hab]
    · simp [hc, axes]
  have hs : robinHessian (axes a) (axes b) = robinHessian (axes b) (axes a) :=
    ((poleRemainder_contDiff one_pos).contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) _ _
  simp only [map_sub, map_add, sub_apply, add_apply] at he
  linarith

theorem robinHessian_coordinate (v : R3) (a : Fin 3) :
    robinHessian (axes a) v = v a / 3 := by
  have he : ∑ b, v b • axes b = v := axes.sum_repr v
  calc
    _ = robinHessian (axes a) (∑ b, v b • axes b) := by rw [he]
    _ = ∑ b, v b * robinHessian (axes a) (axes b) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_eq_single a]
      · rw [robinHessian_diagonal]
        ring
      · intro b _ hb
        rw [robinHessian_mixed (Ne.symm hb), mul_zero]
      · simp

theorem robinHessian_value (x : R3) : robinHessian x x = ‖x‖ ^ 2 / 3 := by
  have he : ∑ b, x b • axes b = x := axes.sum_repr x
  calc
    _ = robinHessian (∑ b, x b • axes b) x := by rw [he]
    _ = ∑ a, x a * robinHessian (axes a) x := by
      rw [map_sum, sum_apply]
      simp only [map_smul, smul_apply, smul_eq_mul]
    _ = _ := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [robinHessian_coordinate]; ring

end SeedCore.V5.B8Delta
