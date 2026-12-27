import SeedCore.V5.Green.B8DeltaPeriodL2

/-!
Every continuous linear functional on the volume L² cell has a
translation-invariant response operator into bounded continuous
functions on the entire covering space. Taking the supremum over all
observation points leaves the exact operator norm unchanged.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real
open scoped BoundedContinuousFunction

namespace SeedCore.V5.B8Delta

variable {L : ℝ}

def periodResponseMap (hL : 0 < L) (T : StrongDual ℝ (periodL2 L)) (f : periodL2 L) :
    R3 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ T (periodTranslate hL x f), T.continuous.comp (periodTranslate_continuous hL f)⟩
    (2 * (‖T‖ * ‖f‖)) (by
      intro x y
      have hb (z : R3) : ‖T (periodTranslate hL z f)‖ ≤ ‖T‖ * ‖f‖ := by
        simpa only [LinearIsometry.norm_map] using T.le_opNorm (periodTranslate hL z f)
      rw [dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb x) (hb y)))

theorem periodResponseMap_apply (hL : 0 < L) (T : StrongDual ℝ (periodL2 L)) (f : periodL2 L)
    (x : R3) : periodResponseMap hL T f x = T (periodTranslate hL x f) := rfl

theorem periodResponseMap_bound (hL : 0 < L) (T : StrongDual ℝ (periodL2 L)) (f : periodL2 L) :
    ‖periodResponseMap hL T f‖ ≤ ‖T‖ * ‖f‖ := by
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x ↦ ?_
  rw [periodResponseMap_apply]
  simpa only [LinearIsometry.norm_map] using T.le_opNorm (periodTranslate hL x f)

def periodResponseOp (hL : 0 < L) (T : StrongDual ℝ (periodL2 L)) :
    periodL2 L →L[ℝ] (R3 →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := periodResponseMap hL T
      map_add' := by
        intro f g
        ext x
        change T (periodTranslate hL x (f + g)) = T (periodTranslate hL x f) + T (periodTranslate hL x g)
        rw [map_add, map_add]
      map_smul' := by
        intro c f
        ext x
        change T (periodTranslate hL x (c • f)) = c • T (periodTranslate hL x f)
        rw [map_smul, map_smul] }
    ‖T‖ (periodResponseMap_bound hL T)

theorem periodResponseOp_apply (hL : 0 < L) (T : StrongDual ℝ (periodL2 L)) (f : periodL2 L)
    (x : R3) : periodResponseOp hL T f x = T (periodTranslate hL x f) := rfl

theorem periodResponseOp_norm (hL : 0 < L) (T : StrongDual ℝ (periodL2 L)) :
    ‖periodResponseOp hL T‖ = ‖T‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (periodResponseMap_bound hL T)) (T.opNorm_le_bound (norm_nonneg (periodResponseOp hL T)) ?_)
  intro f
  have he := (periodResponseOp hL T f).norm_coe_le_norm (0 : R3)
  rw [periodResponseOp_apply, periodTranslate_zero] at he
  exact he.trans ((periodResponseOp hL T).le_opNorm f)

def periodResponse (hL : 0 < L) :
    StrongDual ℝ (periodL2 L) →ₗᵢ[ℝ] (periodL2 L →L[ℝ] (R3 →ᵇ ℝ)) where
  toFun := periodResponseOp hL
  map_add' := by intro S T; ext f x; rfl
  map_smul' := by intro c T; ext f x; rfl
  norm_map' := periodResponseOp_norm hL

theorem periodResponse_apply (hL : 0 < L) (T : StrongDual ℝ (periodL2 L)) (f : periodL2 L)
    (x : R3) : periodResponse hL T f x = T (periodTranslate hL x f) := rfl

theorem periodResponse_periodic (hL : 0 < L) (T : StrongDual ℝ (periodL2 L)) (f : periodL2 L) :
    cubePeriodic L (periodResponse hL T f) := by
  intro a x
  have he : periodMove L (x + L • axes a) = periodMove L x := by
    funext y
    rw [periodMove, ← add_assoc, cubePeriodic_wrap hL a]
    rfl
  have hu : periodTranslate hL (x + L • axes a) f = periodTranslate hL x f := by
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving f (periodMove_preserving hL _)).trans ?_)
    rw [he]
    exact (Lp.coeFn_compMeasurePreserving f (periodMove_preserving hL x)).symm
  rw [periodResponse_apply, periodResponse_apply, hu]

end SeedCore.V5.B8Delta
