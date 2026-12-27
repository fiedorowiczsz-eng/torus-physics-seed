import SeedCore.V5.Green.B8DeltaPeriodicMean
import SeedCore.V5.Green.B8DeltaFixed

/-!
Second-order spatial consistency of the SEED inverse for all classical
C⁴ periodic potentials. The limiting potential and the source have zero
mean. A simultaneous shift of all observation and sampling points is allowed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Laplacian Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L h M M₂ M₄ : ℝ} {k : ℕ} {φ : R3 → ℝ}

def periodMean (L : ℝ) (φ : R3 → ℝ) := (∫ y in periodCell L, φ y) / L ^ 3

def periodNormalized (L : ℝ) (φ : R3 → ℝ) := φ - fun _ ↦ periodMean L φ

theorem periodNormalized_correct (hL : 0 < L) (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 4 φ) :
    cubePeriodic L (periodNormalized L φ) ∧ ContDiff ℝ 4 (periodNormalized L φ) ∧
    periodMean L (periodNormalized L φ) = 0 ∧ Δ (periodNormalized L φ) = Δ φ := by
  refine ⟨fun a x ↦ congrArg (fun z : ℝ ↦ z - periodMean L φ) (hp a x),
    hφ.sub contDiff_const, ?_, ?_⟩
  · have hfin : volume (periodCell L) ≠ ⊤ := by rw [volume_periodCell]; finiteness
    simp only [periodMean, periodNormalized, Pi.sub_apply]
    rw [integral_sub (periodCell_integrable hL hφ.continuous)
      (integrableOn_const (C := (∫ y in periodCell L, φ y) / L ^ 3) hfin),
      setIntegral_const, measureReal_def, volume_periodCell, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hL.le, smul_eq_mul, mul_div_cancel₀ _ (by positivity),
      sub_self, zero_div]
  · have hd : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
    funext x
    rw [periodNormalized, hd.contDiffAt.laplacian_sub contDiffAt_const]
    simp

theorem periodMesh_pos (hL : 0 < L) (k : ℕ) : 0 < periodMesh L k := by
  unfold periodMesh
  positivity

theorem periodMean_neg_laplacian (hL : 0 < L) (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 4 φ) :
    periodMean L (-(Δ φ)) = 0 := by
  obtain ⟨B, _, hb⟩ := hp.derivative_bound hL hφ (n := 4) le_rfl
  have he : Tendsto (fun k ↦ B * periodMesh L k ^ 2 / 4) atTop (𝓝 0) := by
    have hu := (((periodMesh_tendsto L).pow 2).const_mul B).div_const 4
    simpa using hu
  have h := le_of_tendsto_of_tendsto' tendsto_const_nhds he
    (fun k ↦ period_laplacian_bound hp (periodMesh_width L k) (periodMesh_pos hL k) hφ hb)
  rw [abs_nonpos_iff] at h
  simp only [periodMean, Pi.neg_apply, integral_neg, neg_div, h, neg_zero]

/-- Comparison with the sampled solution after matching discrete means.
The use of the absolute mass estimate is independent of the potential. -/
theorem periodic_inverse_error (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (hh : 0 < h) (hφ : ContDiff ℝ 4 φ) (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M)
    (i : Cube k) :
    |meshNewton k h (-(Δ φ)) i - (φ (grid h i) - gridMean k h φ)| ≤
      3 * L ^ 2 * M / 4 * h ^ 2 := by
  have hM₀ := (norm_nonneg _).trans (hM 0)
  rw [abs_sub_comm]
  change |φ (grid h i) - gridMean k h φ - meshNewton k h (fun x ↦ -(Δ φ x)) i| ≤ _
  rw [meshNewton_stencil_defect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Cube k, |chargeGreen (m := k) i j| * (M * h ^ 4 / 4) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (periodic_stencilError hp hw hh hφ hM j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← hw]
      exact (mul_le_mul_of_nonneg_right (chargeGreen_abs_sum (m := k) i)
        (by positivity : 0 ≤ M * h ^ 4 / 4)).trans_eq (by ring)

/-- All sites, including the seams, at any fixed physical period L > 0. -/
theorem meshNewton_periodic_bound (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (hh : 0 < h) (hφ : ContDiff ℝ 4 φ)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M₂) (h₄ : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M₄)
    (i : Cube k) :
    |meshNewton k h (-(Δ φ)) i - periodNormalized L φ (grid h i)| ≤
      (3 * L ^ 2 * M₄ / 4 + 4 * M₂) * h ^ 2 := by
  rw [add_mul]
  refine (abs_sub_le _ (φ (grid h i) - gridMean k h φ) _).trans
    (add_le_add (periodic_inverse_error hp hw hh hφ h₄ i) ?_)
  rw [periodNormalized, Pi.sub_apply, sub_sub_sub_cancel_left, abs_sub_comm]
  exact periodic_quadrature hp hw hh hφ h₂

/-- Uniform in the location of the origin of the sampling lattice. -/
theorem meshNewton_periodic_shift_bound (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (hh : 0 < h) (hφ : ContDiff ℝ 4 φ)
    (h₂ : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M₂) (h₄ : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M₄)
    (u : R3) (i : Cube k) :
    |meshNewton k h (fun x ↦ -(Δ φ (x + u))) i - periodNormalized L φ (grid h i + u)| ≤
      (3 * L ^ 2 * M₄ / 4 + 8 * M₂) * h ^ 2 := by
  have hd : ContDiff ℝ 4 (fun x ↦ φ (x + u)) := by fun_prop
  have he := periodic_inverse_error (hp.translate u) hw hh hd
    (fun x ↦ by rw [iteratedFDeriv_comp_add_right]; exact h₄ _) i
  have he' : |meshNewton k h (fun x ↦ -(Δ φ (x + u))) i -
    (φ (grid h i + u) - shiftedMean k h φ u)| ≤ 3 * L ^ 2 * M₄ / 4 * h ^ 2 := by
    simpa only [shiftedMean, Pi.neg_def, laplacian_translate] using he
  have hc : Continuous (shiftedMean k h φ) := by
    have := hφ.continuous
    unfold shiftedMean gridMean
    fun_prop
  have hb : |shiftedMean k h φ u - gridMean k h φ| ≤ 4 * M₂ * h ^ 2 := by
    have h := (shiftedMean_periodic hp hw).oscillation hh hc ((norm_nonneg _).trans (h₂ 0))
      (shiftedMean_second hφ h₂ k h) u
    simpa only [shiftedMean, add_zero] using h
  have hq : |gridMean k h φ - periodMean L φ| ≤ 4 * M₂ * h ^ 2 :=
    periodic_quadrature hp hw hh hφ h₂
  rw [periodNormalized, Pi.sub_apply, abs_le]
  rw [abs_le] at he' hb hq
  constructor <;> linarith

theorem meshNewton_periodic_rate (hL : 0 < L) (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 4 φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ i : Cube k,
      |meshNewton k (periodMesh L k) (-(Δ φ)) i -
        periodNormalized L φ (grid (periodMesh L k) i)| ≤ C * periodMesh L k ^ 2 := by
  obtain ⟨M₂, h₂₀, h₂⟩ := hp.derivative_bound hL hφ (n := 2) (by decide)
  obtain ⟨M₄, h₄₀, h₄⟩ := hp.derivative_bound hL hφ (n := 4) le_rfl
  exact ⟨3 * L ^ 2 * M₄ / 4 + 4 * M₂, by positivity, fun k ↦
    meshNewton_periodic_bound hp (periodMesh_width L k) (periodMesh_pos hL k) hφ h₂ h₄⟩

theorem meshNewton_periodic_uniform (hL : 0 < L) (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 4 φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i : Cube k,
      |meshNewton k (periodMesh L k) (-(Δ φ)) i -
        periodNormalized L φ (grid (periodMesh L k) i)| < ε := by
  obtain ⟨C, _, hc⟩ := meshNewton_periodic_rate hL hp hφ
  have ht := ((periodMesh_tendsto L).pow 2).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  exact fun i ↦ (hc k i).trans_lt hk

theorem meshNewton_periodic_evaluation (hL : 0 < L) (hp : cubePeriodic L φ)
    (hφ : ContDiff ℝ 4 φ) (x : R3) :
    Tendsto (fun k ↦ meshNewton k (periodMesh L k) (fun y ↦ -(Δ φ (y + x))) (center k))
      atTop (𝓝 (periodNormalized L φ x)) := by
  obtain ⟨M₂, _, h₂⟩ := hp.derivative_bound hL hφ (n := 2) (by decide)
  obtain ⟨M₄, _, h₄⟩ := hp.derivative_bound hL hφ (n := 4) le_rfl
  have ht := ((periodMesh_tendsto L).pow 2).const_mul (3 * L ^ 2 * M₄ / 4 + 8 * M₂)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  have he := meshNewton_periodic_shift_bound hp (periodMesh_width L k) (periodMesh_pos hL k)
    hφ h₂ h₄ x (center k)
  rw [grid_center, zero_add] at he
  rw [Real.dist_eq]
  exact he.trans_lt hk

/-- Uniqueness of the normalized classical periodic solution follows from
the common approximating sequence of actual discrete inverses. -/
theorem periodNormalized_unique {ψ : R3 → ℝ} (hL : 0 < L)
    (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 4 φ)
    (hq : cubePeriodic L ψ) (hψ : ContDiff ℝ 4 ψ) (he : Δ φ = Δ ψ) :
    periodNormalized L φ = periodNormalized L ψ := by
  funext x
  have hu := meshNewton_periodic_evaluation hL hp hφ x
  rw [he] at hu
  exact tendsto_nhds_unique hu (meshNewton_periodic_evaluation hL hq hψ x)

theorem periodic_poisson_unique (hL : 0 < L) (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 4 φ) :
    ∃! ψ : R3 → ℝ, cubePeriodic L ψ ∧ ContDiff ℝ 4 ψ ∧ periodMean L ψ = 0 ∧
      -(Δ ψ) = -(Δ φ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := periodNormalized_correct hL hp hφ
  refine ⟨periodNormalized L φ, ⟨h₁, h₂, h₃, congrArg Neg.neg h₄⟩, ?_⟩
  rintro ψ ⟨hq, hψ, hmean, hd⟩
  have hu := periodNormalized_unique hL hq hψ hp hφ (neg_injective hd)
  simpa only [periodNormalized, hmean, ← Pi.zero_def, sub_zero] using hu

end SeedCore.V5.B8Delta
