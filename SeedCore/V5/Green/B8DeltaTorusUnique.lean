import SeedCore.V5.Green.B8DeltaTorusPoisson
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
Uniqueness of the normalized periodic Green kernel as an integrable
function modulo equality almost everywhere. No continuity is assumed
of the comparison kernel.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Laplacian
open scoped Topology ContDiff

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f g : R3 → ℝ}

def periodInterior (L : ℝ) : Set R3 := {y | ∀ a, |y a| < L / 2}

theorem isOpen_periodInterior (L : ℝ) : IsOpen (periodInterior L) := by
  rw [show periodInterior L = ⋂ a : Fin 3, {y : R3 | |y a| < L / 2}
    by ext y; simp [periodInterior]]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_lt (by fun_prop) continuous_const

theorem periodInterior_margin (hL : 0 < L) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ periodInterior L) :
    ∃ R : ℝ, R < L / 2 ∧ ∀ y, f y ≠ 0 → ∀ a, |y a| ≤ R := by
  by_cases hn : (tsupport f).Nonempty
  · have hm (a : Fin 3) := hc.isCompact.exists_isMaxOn hn
      (show Continuous (fun y : R3 ↦ |y a|) by fun_prop).continuousOn
    choose z hz hu using hm
    obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image (fun a ↦ |z a a|) Finset.univ_nonempty
    refine ⟨|z b b|, hs (hz b) b, ?_⟩
    intro y hy a
    exact (hu a (subset_tsupport f hy)).trans (hb a (Finset.mem_univ _))
  · exact ⟨0, half_pos hL, fun y hy ↦ (hn ⟨y, subset_tsupport f hy⟩).elim⟩

theorem integrable_period_mul (h : IntegrableOn g (periodCell L) volume) (hf : Continuous f) :
    IntegrableOn (fun y ↦ g y * f y) (periodCell L) volume := by
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : R3) L).exists_bound_of_continuousOn hf.continuousOn
  refine (h.norm.mul_const C).mono' (h.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hc y (periodCell_subset_closedBall L hy)) (norm_nonneg _)

theorem torusGreen_pair_unique (hL : 0 < L) (hi : IntegrableOn g (periodCell L) volume)
    (hm : (∫ y in periodCell L, g y) = 0)
    (he : ∀ ψ : R3 → ℝ, cubePeriodic L ψ → ContDiff ℝ 2 ψ →
      (∫ y in periodCell L, g y * (-(Δ ψ y))) = ψ 0 - periodMean L ψ)
    (hp : cubePeriodic L f) (hf : ContDiff ℝ 2 f) :
    (∫ y in periodCell L, g y * f y) = ∫ y in periodCell L, torusGreen L y * f y := by
  have ht := he (torusPotential L f) (torusPotential_periodic hL hp hf.continuous)
    (torusPotential_contDiff hL (n := 2) (by decide) hf)
  have he' (y : R3) : -(Δ (torusPotential L f) y) = f y - periodMean L f :=
    congrFun (torusPotential_poisson hL hp hf) y
  simp only [he', mul_sub] at ht
  rw [integral_sub (integrable_period_mul hi hf.continuous) (hi.mul_const _),
    integral_mul_const, hm, zero_mul, sub_zero, torusPotential_zero_mean hL hp hf, sub_zero,
    torusPotential_formula hL hf.continuous] at ht
  simpa only [add_zero] using ht

theorem ae_eq_of_periodic_pair (hL : 0 < L) (hi : IntegrableOn g (periodCell L) volume)
    (he : ∀ φ : R3 → ℝ, cubePeriodic L φ → ContDiff ℝ 2 φ →
      (∫ y in periodCell L, g y * φ y) = 0) :
    g =ᵐ[volume.restrict (periodCell L)] (0 : R3 → ℝ) := by
  have ht : ∀ᵐ y ∂volume.restrict (periodCell L), y ∈ periodInterior L → g y = 0 := by
    refine (isOpen_periodInterior L).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrable.locallyIntegrableOn _) ?_
    intro φ hφ hc hs
    obtain ⟨R, hr, hR⟩ := periodInterior_margin hL hc hs
    have hp : cubePeriodic L (φ ∘ wrap L) := fun a y ↦ congrArg φ (cubePeriodic_wrap hL a y)
    have hd : ContDiff ℝ 2 (φ ∘ wrap L) :=
      periodize_contDiff (n := 2) hL hr hR (hφ.of_le (by simp))
    refine Eq.trans ?_ (he _ hp hd)
    apply integral_congr_ae
    filter_upwards [periodCell_ae_interior L] with y hy
    have hu : φ (wrap L y) = φ y := periodize_eq hL hr hR (fun a ↦ by linarith [hy a])
    rw [Function.comp_apply, hu, smul_eq_mul, mul_comm]
  filter_upwards [ht, periodCell_ae_interior L] with y hy hk
  exact hy hk

/-- Characterization by the distributional equation and one normalization. -/
theorem torusGreen_unique (hL : 0 < L) (hi : IntegrableOn g (periodCell L) volume)
    (hm : (∫ y in periodCell L, g y) = 0)
    (he : ∀ ψ : R3 → ℝ, cubePeriodic L ψ → ContDiff ℝ 2 ψ →
      (∫ y in periodCell L, g y * (-(Δ ψ y))) = ψ 0 - periodMean L ψ) :
    g =ᵐ[volume.restrict (periodCell L)] torusGreen L := by
  rw [← sub_ae_eq_zero]
  refine ae_eq_of_periodic_pair hL (hi.sub (integrable_torusGreen hL)) ?_
  intro φ hp hφ
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_period_mul hi hφ.continuous)
    (integrable_torusGreen_mul hL hφ.continuous), sub_eq_zero]
  exact torusGreen_pair_unique hL hi hm he hp hφ

end SeedCore.V5.B8Delta
