import SeedCore.V5.Green.B8DeltaPeriodic
import SeedCore.V5.Green.B8DeltaPeriodPartition
import SeedCore.V5.Green.B8DeltaQuadrature

/-!
For a periodic function the sum of all samples is periodic in the
simultaneous shift, with period h. Test its second difference at a point
of maximal absolute deviation. This gives second-order quadrature without
any alignment restriction on the fundamental cube.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open MeasureTheory Metric Laplacian

namespace SeedCore.V5.B8Delta

variable {L h M : ℝ} {k : ℕ} {φ : R3 → ℝ}

theorem cubePeriodic.oscillation (hp : cubePeriodic h φ) (hh : 0 < h) (hc : Continuous φ)
    (hM : 0 ≤ M) (he : ∀ v, |φ (v + v) + φ 0 - 2 * φ v| ≤ M * ‖v‖ ^ 2)
    (u : R3) : |φ u - φ 0| ≤ 4 * M * h ^ 2 := by
  let S := closedBall (0 : R3) (2 * h)
  have hn : S.Nonempty := ⟨0, mem_closedBall_self (by positivity)⟩
  have hc' : Continuous (fun v ↦ |φ v - φ 0|) := (hc.sub continuous_const).abs
  obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall (0 : R3) (2 * h)).exists_isMaxOn
    hn hc'.continuousOn
  have hb (w : R3) : |φ w - φ 0| ≤ |φ v - φ 0| := by
    obtain ⟨y, hy, hy'⟩ := hp.representative hh w
    rw [← hy']
    exact hmax hy
  rw [mem_closedBall, dist_zero_right] at hv
  have he' := (he v).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) hM)
  have ha := abs_sub (φ (v + v) - φ 0) (φ (v + v) + φ 0 - 2 * φ v)
  rw [show φ (v + v) - φ 0 - (φ (v + v) + φ 0 - 2 * φ v) =
    2 * (φ v - φ 0) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  exact (hb u).trans (by linarith [hb (v + v)])

def shiftedMean (k : ℕ) (h : ℝ) (φ : R3 → ℝ) (u : R3) :=
  gridMean k h (fun x ↦ φ (x + u))

theorem shiftedMean_periodic (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L) :
    cubePeriodic h (shiftedMean k h φ) := by
  intro a u
  unfold shiftedMean gridMean
  congr 1
  rw [← Equiv.sum_comp (translation (n := side k) a) (fun i ↦ φ (grid h i + u))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change φ (grid h i + (u + h • axes a)) = φ (grid h (after (n := side k) a i) + u)
  rw [periodic_after hp hw, add_comm u, add_assoc]

theorem shiftedMean_second (hφ : ContDiff ℝ 4 φ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M) (k : ℕ) (h : ℝ) (v : R3) :
    |shiftedMean k h φ (v + v) + shiftedMean k h φ 0 - 2 * shiftedMean k h φ v| ≤
      M * ‖v‖ ^ 2 := by
  have hn : 0 < (Fintype.card (Cube k) : ℝ) := by positivity
  unfold shiftedMean gridMean
  rw [← add_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Cube k, M * ‖v‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [add_sub_cancel_right, add_zero, add_assoc] using
        symmetric_second_spatial hφ hM (grid h i + v) v
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]

theorem periodic_quadrature (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (hh : 0 < h) (hφ : ContDiff ℝ 4 φ) (hM : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M) :
    |gridMean k h φ - (∫ y in periodCell L, φ y) / L ^ 3| ≤ 4 * M * h ^ 2 := by
  have hc : Continuous (shiftedMean k h φ) := by
    have := hφ.continuous
    unfold shiftedMean gridMean
    fun_prop
  rw [abs_sub_comm]
  apply period_mean_bound hh hw hφ.continuous
  intro u
  have he := (shiftedMean_periodic hp hw).oscillation hh hc ((norm_nonneg _).trans (hM 0))
    (shiftedMean_second hφ hM k h) u
  simpa only [shiftedMean, add_zero] using he

theorem gridMean_laplacian_bound (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (hh : 0 < h) (hφ : ContDiff ℝ 4 φ) (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M) :
    |gridMean k h (Δ φ)| ≤ M * h ^ 2 / 4 := by
  have hn : 0 < (Fintype.card (Cube k) : ℝ) := by positivity
  have he := (Finset.abs_sum_le_sum_abs (stencilError (k := k) h φ) Finset.univ).trans
    (Finset.sum_le_sum fun i _ ↦ periodic_stencilError hp hw hh hφ hM i)
  simp only [stencilError, gridLap, Finset.sum_add_distrib, ← Finset.mul_sum, lap_sum_zero,
    zero_add, abs_mul, abs_of_nonneg (sq_nonneg h), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at he
  rw [gridMean, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hh)).mp
  exact he.trans_eq (by ring)

theorem period_laplacian_bound (hp : cubePeriodic L φ) (hw : ((k : ℝ) + 1) * h = L)
    (hh : 0 < h) (hφ : ContDiff ℝ 4 φ) (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M) :
    |(∫ y in periodCell L, Δ φ y) / L ^ 3| ≤ M * h ^ 2 / 4 := by
  rw [← sub_zero ((∫ y in periodCell L, Δ φ y) / L ^ 3)]
  apply period_mean_bound hh hw (laplacian_continuous (hφ.of_le (by norm_num)))
  intro u
  have hd : ContDiff ℝ 4 (fun x ↦ φ (x + u)) := by fun_prop
  have he := gridMean_laplacian_bound (hp.translate u) hw hh hd
    (fun x ↦ by rw [iteratedFDeriv_comp_add_right]; exact hM _)
  simpa only [gridMean, laplacian_translate, sub_zero] using he

end SeedCore.V5.B8Delta
