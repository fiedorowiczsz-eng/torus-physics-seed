import SeedCore.V5.Green.B8DeltaPeriodL2

/-!
Test a bounded continuous output against a continuous weight. Periodic
C² functions determine every functional on the whole Hilbert space:
the Riesz representative is locally tested by compact smooth functions
away from the null faces of the chosen cube.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real InnerProductSpace
open scoped BoundedContinuousFunction

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f : R3 → ℝ}

theorem memLp_period_continuous (L : ℝ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (periodCell L)) := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) L).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with y hy
  exact hB y (periodCell_subset_closedBall L hy)

def periodRestrict (L : ℝ) : (R3 →ᵇ ℝ) →L[ℝ] periodL2 L := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  exact BoundedContinuousFunction.toLp 2 _ ℝ

theorem periodRestrict_eq (L : ℝ) (g : R3 →ᵇ ℝ) :
    periodRestrict L g = (memLp_period_continuous L g.continuous).toLp g := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  exact Lp.ext ((g.coeFn_toLp 2 _ ℝ).trans (memLp_period_continuous L g.continuous).coeFn_toLp.symm)

def periodRead (L : ℝ) (hf : Continuous f) : StrongDual ℝ (R3 →ᵇ ℝ) :=
  (periodPair (memLp_period_continuous L hf)).comp (periodRestrict L)

theorem periodRead_integral (L : ℝ) (hf : Continuous f) (g : R3 →ᵇ ℝ) :
    periodRead L hf g = ∫ y in periodCell L, g y * f y := by
  rw [periodRead, ContinuousLinearMap.comp_apply, periodRestrict_eq,
    (periodPair_integral (memLp_period_continuous L hf)
      (memLp_period_continuous L g.continuous)).2]
  simp only [mul_comm]

theorem periodDual_ext (hL : 0 < L) (S T : StrongDual ℝ (periodL2 L))
    (he : ∀ φ : R3 → ℝ, cubePeriodic L φ → ∀ hφ : ContDiff ℝ 2 φ,
      S ((memLp_period_continuous L hφ.continuous).toLp φ) =
      T ((memLp_period_continuous L hφ.continuous).toLp φ)) : S = T := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  obtain ⟨g, hg⟩ := (toDual ℝ (periodL2 L)).surjective (S - T)
  have hd : periodPair (Lp.memLp g) = S - T := by
    rw [periodPair, Lp.toLp_coeFn]
    exact hg
  have hz : (g : R3 → ℝ) =ᵐ[volume.restrict (periodCell L)] (0 : R3 → ℝ) := by
    refine ae_eq_of_periodic_pair hL ((Lp.memLp g).integrable (by norm_num)) ?_
    intro φ hp hφ
    rw [← (periodPair_integral (Lp.memLp g) (memLp_period_continuous L hφ.continuous)).2,
      hd, sub_apply, he φ hp hφ, sub_self]
  have hu : g = 0 := Lp.ext (hz.trans (Lp.coeFn_zero ℝ 2 _).symm)
  rw [hu, map_zero] at hg
  exact sub_eq_zero.mp hg.symm

end SeedCore.V5.B8Delta
