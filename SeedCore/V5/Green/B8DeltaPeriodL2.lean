import SeedCore.V5.Green.B8DeltaPeriodTransport
import SeedCore.V5.Green.B8DeltaTwoGridDual
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
Strong continuity of wrapped translations on volume L². For bounded
continuous data the moving seam has measure zero at each fixed shift.
Isometry and density then extend the result to all square-integrable data.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {x y : R3}

def periodTranslate (hL : 0 < L) (x : R3) : periodL2 L →ₗᵢ[ℝ] periodL2 L :=
  Lp.compMeasurePreservingₗᵢ ℝ (periodMove L x) (periodMove_preserving hL x)

theorem periodTranslate_apply (hL : 0 < L) (x : R3) {f : R3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    periodTranslate hL x (hf.toLp f) =
      (hf.comp_measurePreserving (periodMove_preserving hL x)).toLp _ := rfl

theorem periodTranslate_zero (hL : 0 < L) (g : periodL2 L) : periodTranslate hL 0 g = g := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving g (periodMove_preserving hL 0)).trans ?_)
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with y hy
  rw [Function.comp_apply, periodMove, add_zero, wrap_on_periodCell hL hy]

theorem periodMove_continuousAt (hL : 0 < L) (hi : periodMove L x y ∈ periodInterior L) :
    ContinuousAt (fun z ↦ periodMove L z y) x := by
  let f := fun z ↦ periodMove L x y + (z - x)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f x = periodMove L x y := by simp [f]
  refine hc.continuousAt.congr ?_
  filter_upwards [hc.continuousAt.eventually ((isOpen_periodInterior L).eventually_mem
    (show f x ∈ periodInterior L by rwa [he]))] with z hz
  rw [← wrap_on_periodCell hL (mem_periodCell_of_abs_lt hz)]
  have hu : f z = y + z - periodShift L (y + x) := by unfold f periodMove wrap; abel
  rw [hu]
  exact ((cubePeriodic_wrap hL).shift_period (y + x)).sub_eq _

theorem periodTranslate_continuous_of_bound (hL : 0 < L) {f : R3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (periodCell L))) (hc : Continuous f)
    {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    Continuous (fun x ↦ periodTranslate hL x (hf.toLp f)) := by
  let μ := volume.restrict (periodCell L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  let g := fun x ↦ f ∘ periodMove L x
  have hg (x) : MemLp (g x) 2 μ := hf.comp_measurePreserving (periodMove_preserving hL x)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let F := fun z y ↦ ‖(g z - g x) y‖ ^ 2
  have hm (z) : AEStronglyMeasurable (F z) μ :=
    ((hg z).sub (hg x)).aestronglyMeasurable.norm.pow 2
  have ha : ∀ᵐ y ∂μ, periodMove L x y ∈ periodInterior L :=
    (periodMove_preserving hL x).quasiMeasurePreserving.ae (periodCell_ae_interior L)
  have ht : Tendsto (fun z ↦ ∫ y, F z y ∂μ) (𝓝 x) (𝓝 0) := by
    have hu := tendsto_integral_filter_of_dominated_convergence (F := F)
      (f := fun _ ↦ (0 : ℝ)) (l := 𝓝 x) (fun _ ↦ (2 * B) ^ 2)
      (Eventually.of_forall hm) ?_ (integrable_const _) ?_
    · rwa [integral_zero] at hu
    · filter_upwards with z
      filter_upwards with y
      rw [show F z y = ‖g z y - g x y‖ ^ 2 from rfl, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      exact (add_le_add (hb _) (hb _)).trans_eq (two_mul _).symm
    · filter_upwards [ha] with y hy
      have hh : Tendsto (fun z ↦ g z y) (𝓝 x) (𝓝 (g x y)) :=
        (hc.tendsto _).comp (periodMove_continuousAt hL hy).tendsto
      simpa only [F, Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (hh.sub_const (g x y)).norm.pow 2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hs := ht.sqrt
  rw [sqrt_zero] at hs
  refine hs.congr (fun z ↦ ?_)
  change √(∫ y, ‖(g z - g x) y‖ ^ 2 ∂μ) = ‖((hg z).sub (hg x)).toLp _‖
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hg z).sub (hg x)).aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.sqrt_eq_rpow, one_div (2 : ℝ)]
  simp only [Real.rpow_two]

theorem periodTranslate_continuous (hL : 0 < L) (g : periodL2 L) :
    Continuous (fun x ↦ periodTranslate hL x g) := by
  let μ := volume.restrict (periodCell L)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := 2) ENNReal.ofNat_ne_top
  refine continuous_of_uniform_approx_of_continuous fun s hs ↦ ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.mp hs
  obtain ⟨f, hf⟩ := hd.exists_dist_lt g hε
  have hm : MemLp (f : R3 → ℝ) 2 μ := f.memLp_top.mono_exponent le_top
  have he : BoundedContinuousFunction.toLp 2 μ ℝ f = hm.toLp f :=
    Lp.ext ((f.coeFn_toLp 2 μ ℝ).trans hm.coeFn_toLp.symm)
  rw [he] at hf
  refine ⟨_, periodTranslate_continuous_of_bound hL hm f.continuous f.norm_coe_le_norm, ?_⟩
  intro x
  exact hu (by rw [(periodTranslate hL x).isometry.dist_eq]; exact hf)

end SeedCore.V5.B8Delta
