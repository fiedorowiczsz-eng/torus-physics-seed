import SeedCore.V5.Green.B8DeltaOperator
import SeedCore.V5.Green.B8DeltaQuadrature
import SeedCore.V5.Green.B8DeltaPeriod

/-!
Second-order convergence for compactly supported C⁴ potentials inside
a fixed period. The source is minus the classical Laplacian. Every
constant in the error bound is independent of the number of grid sites.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R h M₂ M₄ : ℝ} {k : ℕ} {φ : R3 → ℝ}

theorem meshNewton_fixed_bound (hh : 0 < h) (hh1 : h ≤ 1) (hr : 0 < R)
    (hk : R + 2 * h ≤ (↑(k / 2) : ℝ) * h) (hL : ((k : ℝ) + 1) * h = L)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M₂) (h₄ : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M₄)
    (p : Cube k) :
    |meshNewton k h (fun x ↦ -(Δ φ x)) p - periodSolution L φ (grid h p)| ≤
      (6 * (2 * R + 5) ^ 2 * M₄ / 4 + 2 * M₂) * h ^ 2 := by
  have he := meshNewton_error hh hh1 hr (show R ≤ (↑(k / 2) : ℝ) * h by linarith)
    hs hφ ((norm_nonneg _).trans (h₄ 0)) h₄ p
  have hm := gridMean_quadrature hh hk hs hφ hc h₂
  rw [hL] at hm
  rw [add_mul]
  refine (abs_sub_le _ (φ (grid h p) - gridMean k h φ) _).trans (add_le_add he ?_)
  rw [periodSolution, Pi.sub_apply, sub_sub_sub_cancel_left, abs_sub_comm]
  exact hm

def periodMesh (L : ℝ) (k : ℕ) := L / ((k : ℝ) + 1)

theorem periodMesh_width (L : ℝ) (k : ℕ) : ((k : ℝ) + 1) * periodMesh L k = L :=
  mul_div_cancel₀ _ (by positivity)

theorem periodMesh_tendsto (L : ℝ) : Tendsto (periodMesh L) atTop (𝓝 0) :=
  (show Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop from
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop).const_div_atTop L

theorem periodMesh_fits (hr : 0 < R) (hL : R < L / 2) :
    ∀ᶠ k in atTop, 0 < periodMesh L k ∧ periodMesh L k ≤ 1 ∧
      R + 2 * periodMesh L k ≤ (↑(k / 2) : ℝ) * periodMesh L k := by
  have hp : 0 < L := by linarith
  have ht := periodMesh_tendsto L
  filter_upwards [ht.eventually (ge_mem_nhds one_pos),
    ht.eventually (ge_mem_nhds (show (0 : ℝ) < (L - 2 * R) / 6 by linarith))] with k hk hsmall
  have hh : 0 < periodMesh L k := by unfold periodMesh; positivity
  refine ⟨hh, hk, ?_⟩
  change periodMesh L k ≤ (L - 2 * R) / 6 at hsmall
  have he : (k : ℝ) + 1 ≤ 2 * (↑(k / 2) : ℝ) + 2 := by
    exact_mod_cast (show k + 1 ≤ 2 * (k / 2) + 2 by omega)
  linarith [mul_le_mul_of_nonneg_right he hh.le, periodMesh_width L k]

/-- Fixed physical period and the continuous zero mode. No derivative
bounds are assumed in the rate theorem. -/
theorem meshNewton_fixed_rate (hr : 0 < R) (hL : R < L / 2)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ i : Cube k,
      |meshNewton k (periodMesh L k) (fun x ↦ -(Δ φ x)) i -
        periodSolution L φ (grid (periodMesh L k) i)| ≤ C * periodMesh L k ^ 2 := by
  obtain ⟨M₄, h₄₀, h₄⟩ := fourth_derivative_bound hφ hc
  have hk : HasCompactSupport (iteratedFDeriv ℝ 2 φ) := hc.iteratedFDeriv 2
  obtain ⟨M₂, h₂⟩ := hk.exists_bound_of_continuous (hφ.continuous_iteratedFDeriv (by norm_num))
  have h₂₀ := (norm_nonneg _).trans (h₂ 0)
  refine ⟨6 * (2 * R + 5) ^ 2 * M₄ / 4 + 2 * M₂, by positivity, ?_⟩
  filter_upwards [periodMesh_fits hr hL] with k hfit
  exact meshNewton_fixed_bound hfit.1 hfit.2.1 hr hfit.2.2 (periodMesh_width L k) hs hφ hc h₂ h₄

theorem meshNewton_fixed_uniform (hr : 0 < R) (hL : R < L / 2)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i : Cube k,
      |meshNewton k (periodMesh L k) (fun x ↦ -(Δ φ x)) i -
        periodSolution L φ (grid (periodMesh L k) i)| < ε := by
  obtain ⟨C, _, he⟩ := meshNewton_fixed_rate hr hL hs hφ hc
  have ht := ((periodMesh_tendsto L).pow 2).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  filter_upwards [he, ht.eventually (gt_mem_nhds hε)] with k hk hk'
  exact fun i ↦ (hk i).trans_lt hk'

end SeedCore.V5.B8Delta
