import SeedCore.V5.Green.B8DeltaSmoothL2
import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
Wrapped translations act as a strongly continuous representation.
On periodic smooth data the scalar orbit along each straight line
can be differentiated against every functional on the volume space.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Filter InnerProductSpace
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f : R3 → ℝ}

theorem periodMove_move (hL : 0 < L) (x y z : R3) :
    periodMove L y (periodMove L x z) = periodMove L (x + y) z := by
  change wrap L ((z + x - periodShift L (z + x)) + y) = wrap L (z + (x + y))
  rw [sub_add_eq_add_sub, add_assoc]
  exact ((cubePeriodic_wrap hL).shift_period (z + x)).sub_eq _

theorem periodTranslate_add (hL : 0 < L) (x y : R3) (u : periodL2 L) :
    periodTranslate hL x (periodTranslate hL y u) = periodTranslate hL (x + y) u := by
  have he : (periodMove L y) ∘ (periodMove L x) = periodMove L (x + y) :=
    funext (periodMove_move hL x y)
  have ht (f : R3 → ℝ) (hf : MemLp f 2 (volume.restrict (periodCell L))) :
      periodTranslate hL x (periodTranslate hL y (hf.toLp f)) =
        periodTranslate hL (x + y) (hf.toLp f) := by
    rw [periodTranslate_apply, periodTranslate_apply, periodTranslate_apply]
    apply Lp.ext
    refine MemLp.coeFn_toLp _ |>.trans ?_
    refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
    rw [Function.comp_assoc, he]
  simpa only [Lp.toLp_coeFn] using ht u (Lp.memLp u)

theorem periodTranslate_comm (hL : 0 < L) (x y : R3) (u : periodL2 L) :
    periodTranslate hL x (periodTranslate hL y u) = periodTranslate hL y (periodTranslate hL x u) := by
  rw [periodTranslate_add, periodTranslate_add, add_comm x y]

theorem periodTranslate_line (hL : 0 < L) (u : periodL2 L) (v : R3) :
    Continuous (fun t : ℝ ↦ periodTranslate hL (t • v) u) :=
  (periodTranslate_continuous hL u).comp (continuous_id.smul continuous_const)

theorem periodClass_read (hL : 0 < L) (hp : cubePeriodic L f) (hf : Continuous f)
    (g : periodL2 L) (x : R3) :
    toDual ℝ (periodL2 L) g (periodTranslate hL x (periodClass L hf)) =
      ∫ y in periodCell L, g y * f (y + x) := by
  have he := (periodResponse_integral hL (Lp.memLp g) (memLp_period_continuous L hf) x).2
  rw [periodResponse_apply, periodPair, Lp.toLp_coeFn] at he
  simp only [hp.wrap_eq] at he
  exact he

theorem hasDerivAt_periodTranslate (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 1 f)
    (T : StrongDual ℝ (periodL2 L)) (v : R3) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ T (periodTranslate hL (t • v) (periodClass L hf.continuous)))
      (T (periodTranslate hL (t₀ • v) (periodClass L (along_continuous hf v)))) t₀ := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  obtain ⟨g, rfl⟩ := (toDual ℝ (periodL2 L)).surjective T
  have hi : IntegrableOn (g : R3 → ℝ) (periodCell L) volume := (Lp.memLp g).integrable (by norm_num)
  let F := fun (t : ℝ) (y : R3) ↦ g y * f (y + t • v)
  let F' := fun (t : ℝ) (y : R3) ↦ g y * along v f (y + t • v)
  have hc := along_continuous hf v
  obtain ⟨B, hb⟩ := (hp.along_deriv v).uniform_bound hL hc
  have hd (t : ℝ) (y : R3) : HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    have hu : HasDerivAt (fun s : ℝ ↦ y + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
    exact ((hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt t hu).const_mul _
  have hF (t : ℝ) : IntegrableOn (F t) (periodCell L) volume :=
    integrable_period_mul hi (hf.continuous.comp (continuous_id.add continuous_const))
  have hF' (t : ℝ) : IntegrableOn (F' t) (periodCell L) volume :=
    integrable_period_mul hi (hc.comp (continuous_id.add continuous_const))
  simp_rw [periodClass_read hL hp hf.continuous g,
    periodClass_read hL (hp.along_deriv v) hc g]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (periodCell L)) (x₀ := t₀) (F := F) (F' := F')
    (bound := fun y ↦ ‖g y‖ * B) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t ↦ (hF t).aestronglyMeasurable)
    (hF t₀) (hF' t₀).aestronglyMeasurable ?_ (hi.norm.mul_const B)
    (Eventually.of_forall fun y t _ ↦ hd t y)).2
  refine Eventually.of_forall fun y t _ ↦ ?_
  rw [show F' t y = _ from rfl, norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

end SeedCore.V5.B8Delta
