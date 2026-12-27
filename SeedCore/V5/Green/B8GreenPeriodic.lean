import SeedCore.V5.Green.B8GreenDensity

/-! # B8.1. Istnienie okresowego jądra i optymalny wykładnik dla L²

Budujemy jądro jako element L², a nie jako szereg punktowo zbieżny.
Dwustronne oszacowanie błędu dotyczy rzeczywistej interpolacji K/h.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open MeasureTheory UnitAddTorus Filter Topology
open scoped ComplexConjugate

local instance measure_B8GreenPeriodic : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8GreenPeriodic : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def kernelSequence : lp (fun _ : Wave => ℂ) 2 :=
  ⟨fun k => (freeCoeff k : ℂ), by
    apply memℓp_gen
    simpa using freeCoeff_summable⟩

/-- Okresowa funkcja Greena o średniej zero, zdefiniowana w L². -/
def periodicGreen : KernelSpace := mFourierBasis.repr.symm kernelSequence

theorem periodicGreen_repr (k : Wave) :
    mFourierBasis.repr periodicGreen k = (freeCoeff k : ℂ) := by
  rw [periodicGreen, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem periodicGreen_coeff (k : Wave) :
    mFourierCoeff periodicGreen k = (freeCoeff k : ℂ) := by
  rw [← mFourierBasis_repr, periodicGreen_repr]

theorem periodicGreen_mean :
    (∫ t, periodicGreen t ∂torusMeasure) = 0 := by
  simpa only [mFourierCoeff, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul,
    freeCoeff_zero, Complex.ofReal_zero] using periodicGreen_coeff 0

theorem periodicGreen_unique (G : KernelSpace)
    (hg : ∀ k : Wave, mFourierCoeff G k = (freeCoeff k : ℂ)) : G = periodicGreen := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext k
  rw [mFourierBasis_repr, hg, periodicGreen_repr]

theorem periodicGreen_real : ∀ᵐ t ∂torusMeasure, (periodicGreen t).im = 0 := by
  have he : star periodicGreen = periodicGreen := by
    apply periodicGreen_unique
    intro k
    have hc : mFourierCoeff (star periodicGreen : KernelSpace) k = conj (mFourierCoeff periodicGreen (-k)) := by
      simp only [mFourierCoeff, neg_neg, smul_eq_mul, ← integral_conj]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_star periodicGreen] with t ht
      rw [ht, Pi.star_apply, Complex.star_def, mFourier_neg, map_mul]
    rw [hc, periodicGreen_coeff, freeCoeff_even, Complex.conj_ofReal]
  filter_upwards [Lp.coeFn_star periodicGreen] with t ht
  rw [he, Pi.star_apply, Complex.star_def] at ht
  exact Complex.conj_eq_iff_im.mp ht.symm

/-- Tożsamość Parsevala dla różnicy dwóch jąder. -/
theorem density_error_hasSum (N : ℕ) :
    HasSum (fun k : Wave => (densityCoeff N k - freeCoeff k) ^ 2)
      (‖densityLp N - periodicGreen‖ ^ 2) := by
  have he (k : Wave) : inner ℂ (mFourierBasis k) (densityLp N - periodicGreen) =
      ((densityCoeff N k - freeCoeff k : ℝ) : ℂ) := by
    rw [← HilbertBasis.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
      densityLp_repr, periodicGreen_repr, Complex.ofReal_sub]
  simpa only [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    using mFourierBasis.hasSum_norm_inner_sq (densityLp N - periodicGreen)

theorem density_L2_squared (N : ℕ) :
    spacing N / (48 * Real.pi ^ 2) ^ 2 ≤ ‖densityLp N - periodicGreen‖ ^ 2 ∧
    ‖densityLp N - periodicGreen‖ ^ 2 ≤ spacing N := by
  have h := density_error_hasSum N
  rw [← h.tsum_eq]
  exact ⟨(farBox_error N).trans (h.summable.sum_le_tsum (farBox N) (fun _ _ => sq_nonneg _)),
    h.summable.tsum_le_of_sum_le (finite_density_error N)⟩

/-- Rząd h^(1/2) jest optymalny dla samego jądra znormalizowanego do
splotu miarą h³, w tej interpolacji trygonometrycznej. -/
theorem density_L2_sharp (N : ℕ) :
    Real.sqrt (spacing N) / (48 * Real.pi ^ 2) ≤ ‖densityLp N - periodicGreen‖ ∧
    ‖densityLp N - periodicGreen‖ ≤ Real.sqrt (spacing N) := by
  have hl := Real.sqrt_le_sqrt (density_L2_squared N).1
  have hu := Real.sqrt_le_sqrt (density_L2_squared N).2
  rw [Real.sqrt_div (spacing_pos N).le, Real.sqrt_sq (by positivity),
    Real.sqrt_sq (norm_nonneg _)] at hl
  rw [Real.sqrt_sq (norm_nonneg _)] at hu
  exact ⟨hl, hu⟩

theorem density_L2_limit : Tendsto densityLp atTop (𝓝 periodicGreen) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => (density_L2_sharp N).2) ?_
  simpa using spacing_limit.sqrt

/-- W szczególności nie istnieje wspólna stała w oszacowaniu rzędu h²
różnicy samych jąder w normie L². -/
theorem density_L2_not_order_two :
    Tendsto (fun N => ‖densityLp N - periodicGreen‖ / spacing N ^ 2) atTop atTop := by
  have ht : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (48 * Real.pi ^ 2)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).atTop_div_const
      (by positivity)
  refine tendsto_atTop_mono (fun N => ?_) ht
  have hs : spacing N ≤ Real.sqrt (spacing N) := by
    have hh : spacing N ≤ 1 := by
      rw [spacing, div_le_iff₀ (by positivity : 0 < (N : ℝ) + 1), one_mul]
      simp
    exact (Real.le_sqrt (spacing_pos N).le (spacing_pos N).le).mpr
      (by nlinarith [spacing_pos N])
  calc
    _ = spacing N / (48 * Real.pi ^ 2) / spacing N ^ 2 := by rw [spacing]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hs (by positivity)).trans (density_L2_sharp N).1)
      (sq_nonneg _)

end SeedCore.V5.B8Green

end
