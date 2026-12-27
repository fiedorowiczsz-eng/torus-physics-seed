import SeedCore.V5.Green.B8DeltaResponseShift
import SeedCore.V5.Green.B8DeltaMomentSolve
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
The sampling filter is self-adjoint, order preserving, and fixes the
constant class. These statements are for all volume L² classes.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real InnerProductSpace Set Filter

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {z : periodL2 L}

theorem axisAverage_pair (hL : 0 < L) (v : R3) (g z : periodL2 L) :
    inner ℝ g (axisAverage hL v z) =
      ∫ t : ℝ in -(1/2)..1/2, inner ℝ g (periodTranslate hL (t • v) z) := by
  let T := toDualMap ℝ (periodL2 L) g
  rw [axisAverage_apply]
  exact (T.intervalIntegral_comp_comm ((periodTranslate_line hL z v).intervalIntegrable _ _)).symm

theorem axisAverage_swap (hL : 0 < L) (v : R3) (g z : periodL2 L) :
    inner ℝ g (axisAverage hL v z) = inner ℝ (axisAverage hL v g) z := by
  rw [real_inner_comm z (axisAverage hL v g), axisAverage_pair, axisAverage_pair]
  have he (t : ℝ) : inner ℝ g (periodTranslate hL (t • v) z) =
      inner ℝ z (periodTranslate hL ((-t) • v) g) := by
    rw [periodTranslate_inner, neg_smul, real_inner_comm]
  simp_rw [he]
  simpa only [neg_neg] using intervalIntegral.integral_comp_neg
    (a := -(1/2)) (b := 1/2) (fun t : ℝ ↦ inner ℝ z (periodTranslate hL (t • v) g))

theorem axisTent_swap (hL : 0 < L) (v : R3) (g z : periodL2 L) :
    inner ℝ g (axisTent hL v z) = inner ℝ (axisTent hL v g) z := by
  rw [axisTent_apply, axisTent_apply, axisAverage_swap, axisAverage_swap]

theorem tensorTent_swap (hL : 0 < L) (h : ℝ) (g z : periodL2 L) :
    inner ℝ g (tensorTent hL h z) = inner ℝ (tensorTent hL h g) z := by
  simp only [tensorTent, ContinuousLinearMap.comp_apply, axialFilter, axisTent_swap]
  rw [axisTent_comm hL (h • axes 2) (h • axes 1), axisTent_comm hL (h • axes 2) (h • axes 0),
    axisTent_comm hL (h • axes 1) (h • axes 0)]

theorem tensorTent_bound (hL : 0 < L) (h : ℝ) (z : periodL2 L) :
    ‖tensorTent hL h z‖ ≤ ‖z‖ := by
  simp only [tensorTent, ContinuousLinearMap.comp_apply, axialFilter]
  exact (axisTent_bound hL _ _).trans ((axisTent_bound hL _ _).trans (axisTent_bound hL _ _))

theorem periodPair_one (L : ℝ) (z : periodL2 L) :
    inner ℝ (periodClass L (continuous_const (y := 1))) z =
      ∫ x in periodCell L, z x := by
  have he := periodPair_inner (memLp_period_continuous L (continuous_const (y := 1))) (Lp.memLp z)
  simpa only [periodClass, Lp.toLp_coeFn, one_mul] using he

theorem tensorTent_mass (hL : 0 < L) (h : ℝ) (z : periodL2 L) :
    (∫ x in periodCell L, tensorTent hL h z x) = ∫ x in periodCell L, z x := by
  rw [← periodPair_one, tensorTent_swap, tensorTent_const, periodPair_one]

theorem periodTranslate_nonneg (hL : 0 < L) (v : R3)
    (hz : ∀ᵐ x ∂volume.restrict (periodCell L), 0 ≤ z x) :
    ∀ᵐ x ∂volume.restrict (periodCell L), 0 ≤ periodTranslate hL v z x := by
  filter_upwards [Lp.coeFn_compMeasurePreserving z (periodMove_preserving hL v),
    (periodMove_preserving hL v).quasiMeasurePreserving.ae hz] with x he hx
  exact he.symm ▸ hx

theorem periodPair_indicator {s : Set R3} (hs : MeasurableSet s)
    (hm : MemLp (s.indicator (fun _ ↦ (1 : ℝ))) 2 (volume.restrict (periodCell L)))
    (z : periodL2 L) :
    inner ℝ (hm.toLp _) z = ∫ x in s, z x ∂volume.restrict (periodCell L) := by
  have he := periodPair_inner hm (Lp.memLp z)
  rw [Lp.toLp_coeFn] at he
  rw [he, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [hx]

theorem axisAverage_nonneg (hL : 0 < L) (v : R3)
    (hz : ∀ᵐ x ∂volume.restrict (periodCell L), 0 ≤ z x) :
    ∀ᵐ x ∂volume.restrict (periodCell L), 0 ≤ axisAverage hL v z x := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  refine ae_nonneg_of_forall_setIntegral_nonneg
    ((Lp.memLp (axisAverage hL v z)).integrable (by norm_num)) ?_
  intro s hs _
  have hm := (memLp_period_continuous L (continuous_const (y := (1 : ℝ)))).indicator
    hs.nullMeasurableSet
  rw [← periodPair_indicator hs hm, axisAverage_pair]
  refine intervalIntegral.integral_nonneg_of_forall (by norm_num) fun t ↦ ?_
  rw [periodPair_indicator hs hm]
  exact integral_nonneg_of_ae (ae_restrict_of_ae (periodTranslate_nonneg hL (t • v) hz))

theorem tensorTent_nonneg (hL : 0 < L) (h : ℝ)
    (hz : ∀ᵐ x ∂volume.restrict (periodCell L), 0 ≤ z x) :
    ∀ᵐ x ∂volume.restrict (periodCell L), 0 ≤ tensorTent hL h z x := by
  simp only [tensorTent, ContinuousLinearMap.comp_apply, axialFilter, axisTent_apply]
  exact axisAverage_nonneg hL _ (axisAverage_nonneg hL _ (axisAverage_nonneg hL _
    (axisAverage_nonneg hL _ (axisAverage_nonneg hL _ (axisAverage_nonneg hL _ hz)))))

end SeedCore.V5.B8Delta
