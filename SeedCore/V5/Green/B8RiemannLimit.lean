import SeedCore.V5.Green.B8RiemannSymbol
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Infinite-volume limit of the singular three-dimensional Green sum

For each fixed displacement on the unit lattice the step functions converge
in L¹. Their integrals are exactly the finite Fourier sums, with no quadrature
error left in the identification. The lattice spacing stays fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

/-- Constant interpolation on half-open cubes. -/
def interpolate (N : ℕ) (f : Freq → ℂ) (ξ : Freq) : ℂ :=
  ∑ k : Grid N, (cell k).indicator (fun _ => f (node k)) ξ

/-- Centered representatives of the N³ Fourier modes. -/
def centeredSum (N : ℕ) (x : Site) : ℂ :=
  (1 / (N : ℂ) ^ 3) * ∑ k : Grid N, mode x (node k)

/-- Fourier integral on the infinite cubic lattice, in lattice units. -/
def infiniteGreen (x : Site) : ℂ := ∫ ξ in zone, mode x ξ

variable {N : ℕ} {ξ : Freq}

theorem interpolate_on_cell (f : Freq → ℂ) {k : Grid N} (h : ξ ∈ cell k) :
    interpolate N f ξ = f (node k) := by
  classical
  unfold interpolate
  rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem h _
  · intro j _ hj
    exact Set.indicator_of_notMem (fun hj' => hj (cell_unique hj' h)) _
  · simp

theorem piece_integrable (k : Grid N) (f : Freq → ℂ) :
    IntegrableOn ((cell k).indicator fun _ => f (node k)) zone := by
  exact ((integrable_indicator_iff (cell_measurable k)).2
    (integrableOn_const (C := f (node k)) (cell_volume_finite k))).integrableOn

theorem interpolate_integrable (N : ℕ) (f : Freq → ℂ) :
    IntegrableOn (interpolate N f) zone :=
  integrable_finsetSum _ fun k _ => piece_integrable k f

theorem integral_interpolate (N : ℕ) (f : Freq → ℂ) :
    (∫ ξ in zone, interpolate N f ξ) = (1 / (N : ℂ) ^ 3) * ∑ k : Grid N, f (node k) := by
  unfold interpolate
  rw [integral_finsetSum _ (fun k _ => piece_integrable k f), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setIntegral_indicator (cell_measurable k), inter_eq_self_of_subset_right (cell_subset_zone k),
    setIntegral_const, cell_volume, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_one, div_pow, one_pow]

theorem interpolate_tendsto {f : Freq → ℂ} (h : ξ ∈ zone) (hf : ContinuousAt f ξ) :
    Tendsto (fun N => interpolate N f ξ) atTop (𝓝 (f ξ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  have he : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < δ :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
  filter_upwards [he, eventually_gt_atTop 0] with N hN hn
  obtain ⟨k, hk⟩ := exists_cell hn h
  rw [interpolate_on_cell f hk]
  exact hd ((cell_dist_le hk).trans_lt hN)

theorem interpolate_mode_bound (x : Site) (hn : 0 < N) :
    ∀ᵐ ξ ∂(volume.restrict zone), ‖interpolate N (mode x) ξ‖ ≤ envelope ξ := by
  filter_upwards [ae_zone_nonzero] with ξ h
  obtain ⟨k, hk⟩ := exists_cell hn h.1
  rw [interpolate_on_cell _ hk]
  exact node_mode_le_envelope x hk h.2

theorem interpolate_mode_tendsto_ae (x : Site) :
    ∀ᵐ ξ ∂(volume.restrict zone),
      Tendsto (fun N => interpolate N (mode x) ξ) atTop (𝓝 (mode x ξ)) := by
  filter_upwards [ae_zone_nonzero] with ξ h
  exact interpolate_tendsto h.1 (mode_continuousAt x h.1 h.2)

/-- Stronger than convergence of integrals, since the oscillatory error is
estimated in absolute value before integration. -/
theorem interpolate_mode_tendsto_L1 (x : Site) :
    Tendsto (fun N => ∫ ξ in zone, ‖interpolate N (mode x) ξ - mode x ξ‖) atTop (𝓝 0) := by
  have hs : Tendsto (fun N => ∫ ξ in zone, ‖interpolate N (mode x) ξ - mode x ξ‖)
      atTop (𝓝 (∫ _ : Freq in zone, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => envelope y + envelope y)
      (Eventually.of_forall fun N => ?_) ?_ (Integrable.add envelope_integrable envelope_integrable) ?_
    · exact ((interpolate_integrable N (mode x)).sub
        (mode_integrable x)).norm.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with N hn
      filter_upwards [interpolate_mode_bound x hn, ae_zone_nonzero] with y hy hy'
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add hy (mode_le_envelope x hy'.1 hy'.2))
    · filter_upwards [interpolate_mode_tendsto_ae x] with y hy
      exact tendsto_iff_norm_sub_tendsto_zero.mp hy
  simpa only [integral_zero] using hs

theorem centeredSum_error (N : ℕ) (x : Site) :
    ‖centeredSum N x - infiniteGreen x‖ ≤
      ∫ ξ in zone, ‖interpolate N (mode x) ξ - mode x ξ‖ := by
  rw [centeredSum, ← integral_interpolate, infiniteGreen,
    ← integral_sub (interpolate_integrable N (mode x)) (mode_integrable x)]
  exact norm_integral_le_integral_norm _

/-- Convergence for the full sequence of side lengths at every fixed lattice site. -/
theorem centeredSum_tendsto (x : Site) :
    Tendsto (fun N => centeredSum N x) atTop (𝓝 (infiniteGreen x)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _) (fun N => centeredSum_error N x)
      (interpolate_mode_tendsto_L1 x)

end SeedCore.V5.B8Riemann

end
